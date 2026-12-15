"""단타 가격 내비 — 실제 한국 주식 시세 기반 백엔드.

공개 소스(네이버 금융 / Npay 증권)만 사용한다. 키 없음.
  - 실시간 시세(여러 종목 한 번에): polling.finance.naver.com/api/realtime/domestic/stock/{codes}
  - 일봉(3개월): api.stock.naver.com/chart/domestic/item/{code}/day
  - 종목 통합 정보(수급·시총·52주): m.stock.naver.com/api/stock/{code}/integration
  - 뉴스: m.stock.naver.com/api/news/stock/{code}
  - 검색: ac.stock.naver.com/ac?q=...&target=stock

요청당 10초 제한이 있으므로 계산 결과를 SQLite에 4분간 캐시하고,
갱신이 실패하면 오래된 캐시라도 그대로 돌려준다.
"""

import datetime as dt
import html
import json
import math
import os
import re
import sqlite3
import statistics
import time
from concurrent.futures import ThreadPoolExecutor

import requests
from flask import Flask, Response, jsonify, request, send_from_directory

app = Flask(__name__)

DATA_DIR = os.environ.get("DATA_DIR") or "/tmp/salkka_malkka"
os.makedirs(DATA_DIR, exist_ok=True)
DB_PATH = os.path.join(DATA_DIR, "stockcache.sqlite3")
_HERE = os.path.dirname(os.path.abspath(__file__))
_BUNDLED_DART = os.path.join(_HERE, "dart_cache.db")
if not os.path.exists(_BUNDLED_DART):
    _BUNDLED_DART = os.path.join(_HERE, "api", "dart_cache.db")
DART_DB = _BUNDLED_DART if os.path.exists(_BUNDLED_DART) else os.path.join(DATA_DIR, "dart_cache.db")

CACHE_TTL = 240          # 4분
HTTP_TIMEOUT = 4
CARD_COUNT = 20

UA = {
    "User-Agent": (
        "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) "
        "AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "ko-KR,ko;q=0.9",
}

# 시총·거래대금 상위로 늘 주목받는 국내 종목 풀(코스피+코스닥).
# 이름은 외우지 않고 실제 응답에서 받아 쓴다.
POOL = [
    "005930", "000660", "012450", "034020", "267260", "064350", "042660", "010140",
    "373220", "006400", "247540", "086520", "196170", "028300", "005380", "000270",
    "035420", "035720", "068270", "005490", "003670", "259960", "403870", "128940",
    "105560", "096770", "010130", "058470",
]
REPRESENTATIVES = ["005930", "000660"]

POSITIVE_WORDS = [
    "수주", "계약", "최대", "흑자", "상향", "수출", "확대", "승인", "호실적", "신고가",
    "목표가", "매수", "수혜", "공급", "진출", "협력", "역대", "돌파", "개선",
]
NEGATIVE_WORDS = [
    "하락", "급락", "우려", "부담", "적자", "리콜", "소송", "조사", "약세", "매도",
    "축소", "차익", "경고", "손실", "실망", "악재", "불확실",
]

DART_KIND_LABEL = {"good": "호재", "bad": "악재", "neutral": "중립"}


# ---------------------------------------------------------------- infra ---

def _db():
    conn = sqlite3.connect(DB_PATH, timeout=8)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(
        "CREATE TABLE IF NOT EXISTS cache (key TEXT PRIMARY KEY, ts REAL, val TEXT)"
    )
    return conn


def cache_get(key):
    """(값, 나이초) — 없으면 (None, None)."""
    try:
        conn = _db()
        row = conn.execute("SELECT ts, val FROM cache WHERE key=?", (key,)).fetchone()
        conn.close()
        if not row:
            return None, None
        return json.loads(row[1]), max(0.0, time.time() - row[0])
    except Exception:
        return None, None


def cache_put(key, obj):
    try:
        conn = _db()
        conn.execute(
            "INSERT OR REPLACE INTO cache (key, ts, val) VALUES (?, ?, ?)",
            (key, time.time(), json.dumps(obj, ensure_ascii=False)),
        )
        conn.commit()
        conn.close()
    except Exception:
        pass


def _get_json(url, timeout=HTTP_TIMEOUT):
    for _ in range(2):
        try:
            r = requests.get(url, headers=UA, timeout=timeout)
            if r.status_code == 200:
                return r.json()
        except Exception:
            time.sleep(0.15)
    return None


def _num(v):
    """'175,500' / '1,170억' / '-' → 정수(원). 실패하면 None."""
    if v is None:
        return None
    if isinstance(v, (int, float)):
        return float(v)
    s = str(v).strip()
    if not s or s in ("-", "N/A"):
        return None
    mult = 1
    if s.endswith("조"):
        mult, s = 10 ** 12, s[:-1]
    elif s.endswith("억"):
        mult, s = 10 ** 8, s[:-1]
    elif s.endswith("만"):
        mult, s = 10 ** 4, s[:-1]
    s = s.replace(",", "").replace("+", "").replace("원", "").replace("%", "").strip()
    try:
        val = float(s) * mult
    except Exception:
        return None
    return float(val)


def _kst_now():
    return dt.datetime.utcnow() + dt.timedelta(hours=9)


def _business_days_back(n, today=None):
    """오늘 포함 최근 n영업일(주말 제외). 최신이 앞."""
    d = today or _kst_now().date()
    out = []
    while len(out) < n:
        if d.weekday() < 5:
            out.append(d)
        d -= dt.timedelta(days=1)
    return out


# --------------------------------------------------------------- dart ---

def _dart_rows(code, days=8):
    """금감원 DART 공시 캐시(sync_dart.py 산출)에서 이 종목의 최근 공시."""
    if not code or not os.path.exists(DART_DB):
        return []
    cutoff = (_kst_now().date() - dt.timedelta(days=days)).strftime("%Y%m%d")
    try:
        conn = sqlite3.connect(DART_DB, timeout=4)
        rows = conn.execute(
            "SELECT rcept_no, rcept_dt, corp_name, report_nm, kind, weight, tags"
            " FROM disclosures WHERE stock_code=? AND rcept_dt>=?"
            " ORDER BY rcept_dt DESC, rcept_no DESC",
            (code, cutoff),
        ).fetchall()
        conn.close()
    except Exception:
        return []
    out, seen = [], set()
    for rno, rdt, cname, nm, kind, weight, tags in rows:
        nm = (nm or "").strip()
        key = re.sub(r"\[.*?\]\s*", "", nm)  # [기재정정] 같은 꼬리표는 같은 공시로 본다
        if key in seen:
            continue
        seen.add(key)
        out.append(
            {
                "rcept_no": rno,
                "rcept_dt": rdt,
                "corp_name": cname or "",
                "report_nm": nm,
                "kind": kind or "neutral",
                "weight": weight or "minor",
                "tags": tags or "",
                "url": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}",
                "date": f"{rdt[4:6]}/{rdt[6:8]}" if len(rdt or "") == 8 else "",
            }
        )
    return out


def _dart_synced_label():
    """캐시를 마지막으로 갱신한 시각 (MM/DD HH:MM)."""
    stamp = _dart_synced_at()
    return f"{stamp.month:02d}/{stamp.day:02d} {stamp:%H:%M}" if stamp else ""


def _dart_synced_at():
    """마지막 갱신 시각(datetime). 없으면 None."""
    if not os.path.exists(DART_DB):
        return None
    try:
        conn = sqlite3.connect(DART_DB, timeout=4)
        row = conn.execute("SELECT val FROM meta WHERE key='last_sync'").fetchone()
        conn.close()
        if not row:
            return None
        return dt.datetime.fromisoformat(row[0])
    except Exception:
        return None


def _dart_age_days():
    """자료가 며칠 전 것인지(영업일 감각 없이 달력일). 모르면 None."""
    stamp = _dart_synced_at()
    if not stamp:
        return None
    return max(0, (_kst_now().date() - stamp.date()).days)


def _dart_view(rows, limit=4):
    """화면에 그릴 공시 목록 — 주요 공시를 먼저, 최근 순."""
    pick = [r for r in rows if r["weight"] == "major"] + [r for r in rows if r["weight"] != "major"]
    return [
        {
            "title": r["report_nm"],
            "date": r["date"],
            "kind": r["kind"],
            "kindLabel": DART_KIND_LABEL.get(r["kind"], "중립"),
            "major": r["weight"] == "major",
            "tags": r["tags"],
            "url": r["url"],
        }
        for r in pick[:limit]
    ]


def _dart_check(rows, dart_ok, age_days=None):
    """OX 1번 — 금감원 DART 공식 공시 유무·실제 제목.

    age_days 은 자료가 며칠 전 것인지. 이틀 이상 지났으면 '없다'고 단정하지 않는다.
    """
    if not dart_ok:
        return None
    stale = age_days is not None and age_days >= 2
    asof = _dart_synced_label()
    if not asof:      # 언제 받은 자료인지 모르면 단정하지 않고 기사 쪽 판단으로 돌린다
        return None
    bd3 = _business_days_back(3)[-1].strftime("%Y%m%d")
    in3 = [r for r in rows if r["rcept_dt"] >= bd3]
    major3 = [r for r in in3 if r["weight"] == "major"]
    major7 = [r for r in rows if r["weight"] == "major"]

    def head(r):
        nm = r["report_nm"]
        if len(nm) > 34:
            nm = nm[:33].rstrip() + "…"
        return f"'{nm}'({r['date']})"

    def label(r):
        return r["tags"] or DART_KIND_LABEL.get(r["kind"], "중립")

    if major3:
        goods = [r for r in major3 if r["kind"] == "good"]
        bads = [r for r in major3 if r["kind"] == "bad"]
        if bads and not goods:
            r = bads[0]
            return ("X", "x", f"네, DART 공시 {head(r)} — {label(r)}라 조심하세요")
        if goods and not bads:
            r = goods[0]
            extra = "" if len(goods) == 1 else f" 외 {len(goods) - 1}건"
            return ("O", "o", f"네, DART 공시 {head(r)}{extra} — {label(r)}")
        return (
            "?",
            "q",
            f"엇갈림 · DART {head(bads[0] if bads else major3[0])} 등 {len(major3)}건"
            f" (호재 {len(goods)}·악재 {len(bads)})",
        )
    if in3:
        r = in3[0]
        more = "" if len(in3) == 1 else f" 외 {len(in3) - 1}건"
        return (
            "?",
            "q",
            f"금감원 DART 공시 {head(r)}{more} — {label(r)}, 주가에 큰 영향은 없어요",
        )
    if major7:
        r = major7[0]
        mark = "O" if r["kind"] == "good" else ("X" if r["kind"] == "bad" else "?")
        cls = {"O": "o", "X": "x"}.get(mark, "q")
        tail = f" (자료 {asof} 기준)" if stale else ""
        return (
            mark,
            cls,
            f"최근 3일 공시는 없고, {head(r)} DART 공시 — {label(r)}{tail}",
        )
    if stale:
        return (
            "?",
            "q",
            f"DART 자료가 {asof} 기준이라 최근 공시는 직접 확인해 주세요",
        )
    return ("?", "q", "최근 3일 금감원 DART 공식 공시 없음 · 소문만으로는 사지 마세요")


def _fmt(n):
    return f"{int(round(n)):,}"


def _comma(v):
    return f"{_fmt(round(v))}원"


def tick_size(p):
    if p < 2000:
        return 1
    if p < 5000:
        return 5
    if p < 20000:
        return 10
    if p < 50000:
        return 50
    if p < 200000:
        return 100
    if p < 500000:
        return 500
    return 1000


def snap(p, mode="near"):
    """KRX 호가 단위로 맞춘다."""
    if not p or p <= 0:
        return 0
    t = tick_size(p)
    if mode == "down":
        return int(math.floor(p / t) * t)
    if mode == "up":
        return int(math.ceil(p / t) * t)
    return int(round(p / t) * t)


def _big(n):
    """수량을 '53만주'처럼 읽기 쉽게."""
    if n is None:
        return "0주"
    a = abs(n)
    sign = "+" if n > 0 else ("-" if n < 0 else "")
    if a >= 10 ** 8:
        return f"{sign}{a / 10 ** 8:.1f}억주"
    if a >= 10 ** 4:
        return f"{sign}{a / 10 ** 4:.0f}만주"
    return f"{sign}{a:,}주"


def _value_kr(n):
    if n is None:
        return "-"
    if n >= 10 ** 12:
        return f"{n / 10 ** 12:,.1f}조원"
    if n >= 10 ** 8:
        return f"{n / 10 ** 8:,.0f}억원"
    return f"{n:,}원"


# -------------------------------------------------------------- sources ---

def fetch_quotes(codes):
    if not codes:
        return {}
    url = (
        "https://polling.finance.naver.com/api/realtime/domestic/stock/"
        + ",".join(codes)
    )
    data = _get_json(url, timeout=8)
    out = {}
    if not data:
        return out
    for d in data.get("datas") or []:
        code = d.get("itemCode")
        if code:
            out[code] = d
    return out


def fetch_chart(code, days=120):
    end = _kst_now().date()
    start = end - dt.timedelta(days=days)
    url = (
        f"https://api.stock.naver.com/chart/domestic/item/{code}/day"
        f"?startDateTime={start:%Y%m%d}&endDateTime={end:%Y%m%d}"
    )
    data = _get_json(url)
    if not isinstance(data, list):
        return []
    rows = []
    for d in data:
        try:
            rows.append(
                {
                    "date": str(d.get("localDate")),
                    "close": float(d.get("closePrice")),
                    "open": float(d.get("openPrice")),
                    "high": float(d.get("highPrice")),
                    "low": float(d.get("lowPrice")),
                    "vol": float(d.get("accumulatedTradingVolume") or 0),
                }
            )
        except Exception:
            continue
    rows.sort(key=lambda r: r["date"])
    return rows


def fetch_dynamic_universe():
    """코스피·코스닥 실시간 거래상위·상승상위 종목을 긁어 기본 POOL과 합친 동적 후보군을 만든다."""
    cache_key = "dyn_universe_v1"
    cached, age = cache_get(cache_key)
    if cached is not None and age is not None and age < CACHE_TTL:
        return cached

    urls = [
        "https://m.stock.naver.com/api/stocks/quantTop/KOSPI?page=1&pageSize=15",
        "https://m.stock.naver.com/api/stocks/quantTop/KOSDAQ?page=1&pageSize=15",
        "https://m.stock.naver.com/api/stocks/up/KOSPI?page=1&pageSize=15",
        "https://m.stock.naver.com/api/stocks/up/KOSDAQ?page=1&pageSize=15",
    ]
    dyn_codes = []
    seen = set()

    def _grab(u):
        try:
            r = requests.get(u, headers=UA, timeout=HTTP_TIMEOUT)
            if r.ok:
                return r.json().get("stocks") or []
        except Exception:
            pass
        return []

    with ThreadPoolExecutor(max_workers=4) as ex:
        for items in ex.map(_grab, urls):
            for it in items:
                if it.get("stockEndType") != "stock":
                    continue
                code = it.get("itemCode")
                name = it.get("stockName") or ""
                if not code or code in seen:
                    continue
                # 스팩·우선주(끝자리 5/7/9 등 일부 제외) 간단 필터
                if "스팩" in name or name.endswith("우") or name.endswith("우B"):
                    continue
                try:
                    chg = float(it.get("fluctuationsRatio") or 0.0)
                except Exception:
                    chg = 0.0
                if -5.0 <= chg <= 13.5:
                    seen.add(code)
                    dyn_codes.append(code)

    merged = list(dict.fromkeys(dyn_codes[:16] + POOL))[:28]
    cache_put(cache_key, merged)
    return merged


def fetch_us_macro():
    """나스닥(.IXIC)과 필라델피아 반도체(.SOX) 지수의 전일 등락률을 캐시해서 가져온다."""
    cache_key = "us_macro_v1"
    cached, age = cache_get(cache_key)
    if cached is not None and age is not None and age < 600:
        return cached

    res = {"nasdaq": 0.0, "sox": 0.0, "dji": 0.0}
    try:
        for sym, key in [(".IXIC", "nasdaq"), (".SOX", "sox"), (".DJI", "dji")]:
            r = requests.get(f"https://api.stock.naver.com/index/{sym}/basic", headers=UA, timeout=HTTP_TIMEOUT)
            if r.ok:
                d = r.json()
                res[key] = float(d.get("fluctuationsRatio") or 0.0)
    except Exception as e:
        app.logger.warning("fetch_us_macro error: %s", e)

    cache_put(cache_key, res)
    return res


def fetch_asking_price(code):
    """호가창 정보 (총 매수/매도 잔량, 5~10단계 호가별 잔량)."""
    cache_key = f"asking:{code}"
    cached, age = cache_get(cache_key)
    if cached is not None and age is not None and age < 60:
        return cached

    url = f"https://m.stock.naver.com/api/stock/{code}/askingPrice"
    try:
        r = requests.get(url, headers=UA, timeout=HTTP_TIMEOUT)
        if r.ok:
            d = r.json()
            cache_put(cache_key, d)
            return d
    except Exception as e:
        app.logger.warning("fetch_asking_price %s: %s", code, e)
    return {}


def fetch_integration(code):
    return _get_json(f"https://m.stock.naver.com/api/stock/{code}/integration") or {}


def fetch_news(code, size=4):
    data = _get_json(
        f"https://m.stock.naver.com/api/news/stock/{code}?pageSize={size}&page=1"
    )
    items = []
    if not isinstance(data, list):
        return items
    for group in data:
        for it in group.get("items") or []:
            stamp = str(it.get("datetime") or "")
            items.append(
                {
                    "title": html.unescape(it.get("titleFull") or it.get("title") or ""),
                    "office": it.get("officeName") or "",
                    "datetime": stamp,
                    "link": it.get("mobileNewsUrl") or "",
                }
            )
    items.sort(key=lambda x: x["datetime"], reverse=True)
    return items[:size]


def search_stocks(q, limit=5):
    data = _get_json("https://ac.stock.naver.com/ac?q=" + requests.utils.quote(q) + "&target=stock")
    out = []
    if not isinstance(data, dict):
        return out
    for it in data.get("items") or []:
        if it.get("category") != "stock":
            continue
        out.append(
            {
                "code": it.get("code"),
                "name": it.get("name"),
                "market": it.get("typeName") or it.get("typeCode") or "",
            }
        )
        if len(out) >= limit:
            break
    return out


# ------------------------------------------------------------- analysis ---

def _quote_state(quote):
    """(현재가, 등락률, 오늘 거래대금, 장 상태) — 장 시작 전이면 값이 비어 있다."""
    price = _num(quote.get("closePrice"))
    chg = _num(quote.get("fluctuationsRatioRaw"))
    if chg is None:
        chg = _num(quote.get("fluctuationsRatio"))
    value = _num(quote.get("accumulatedTradingValueRaw"))
    if value is None:
        value = _num(quote.get("accumulatedTradingValue"))
    status = quote.get("marketStatus") or ""
    has_session = bool(value and value > 0)
    return price, (chg or 0.0), value, status, has_session


def _flows(integration):
    """최근 3거래일 외국인·기관 순매수 합계."""
    rows = integration.get("dealTrendInfos") or []
    try:
        rows = sorted(rows, key=lambda r: str(r.get("bizdate")), reverse=True)[:3]
    except Exception:
        rows = rows[:3]
    f = o = p = 0
    f_have = o_have = False
    for r in rows:
        fv = _num(r.get("foreignerPureBuyQuant"))
        ov = _num(r.get("organPureBuyQuant"))
        try:
            p += _num(r.get("individualPureBuyQuant")) or 0
        except Exception:
            pass
        if fv is not None:
            f += fv
            f_have = True
        if ov is not None:
            o += ov
            o_have = True
    return {
        "foreign": f if f_have else None,
        "organ": o if o_have else None,
        "individual": p,
        "days": len(rows),
    }


def _info_map(integration):
    out = {}
    for it in integration.get("totalInfos") or []:
        code = it.get("code")
        if code:
            out[code] = it.get("value")
    return out


def _news_sentiment(news, name, last_date):
    """회사 이름이 실제로 들어간 기사만 보고 (분위기, 오늘자 여부, 대표 기사)를 낸다."""
    own = [n for n in (news or []) if name and name in n["title"]]
    if not own:
        return "none", False, None
    latest = own[0]
    today = latest["datetime"][:8] == last_date.replace("-", "")
    score = 0
    for n in own[:3]:
        t = n["title"]
        score += sum(1 for w in POSITIVE_WORDS if w in t)
        score -= sum(1 for w in NEGATIVE_WORDS if w in t)
    mood = "up" if score >= 2 else ("down" if score <= -2 else "flat")
    return mood, today, latest


def _analyze_backtest(chart):
    """과거 3개월간 거래량이 평소 2배 이상 터진 날들의 실제 고점 도달폭 및 익일 수익률 통계."""
    if len(chart) < 20:
        return {"samples": 0, "avg_peak_pct": 2.5, "win_rate": 50.0}

    peaks = []
    wins = 0
    for i in range(10, len(chart) - 1):
        prev_10_vol = statistics.fmean(r["vol"] for r in chart[i - 10:i])
        cur = chart[i]
        if prev_10_vol > 0 and cur["vol"] >= prev_10_vol * 1.8:
            o = cur["open"] or cur["close"]
            h = cur["high"]
            if o > 0:
                peak_pct = (h / o - 1) * 100
                peaks.append(peak_pct)
                # 다음 날 종가가 당일 종가보다 높으면 승리
                if chart[i + 1]["close"] > cur["close"]:
                    wins += 1

    if not peaks:
        return {"samples": 0, "avg_peak_pct": 2.8, "win_rate": 50.0}

    return {
        "samples": len(peaks),
        "avg_peak_pct": round(statistics.fmean(peaks), 1),
        "win_rate": round(wins / len(peaks) * 100, 1),
    }


def _parse_orderbook_walls(asking, price):
    """호가창에서 의미 있는 두꺼운 매수벽 / 매도벽 가격을 추출한다."""
    if not asking or not price:
        return None, None, 1.0

    total_sell = _num(asking.get("totalSell")) or 1
    total_buy = _num(asking.get("totalBuy")) or 1
    buy_power_ratio = total_buy / total_sell if total_sell > 0 else 1.0

    sell_info = asking.get("sellInfo") or []
    buy_info = asking.get("buyInfos") or asking.get("buyInfo") or []

    # 매도벽 (현재가 위에서 잔량 가장 몰린 가격)
    sell_wall = None
    max_sell_cnt = 0
    for item in sell_info:
        p = _num(item.get("price"))
        c = _num(item.get("count"))
        if p and p > price and c > max_sell_cnt:
            max_sell_cnt = c
            sell_wall = p

    # 매수벽 (현재가 아래에서 잔량 가장 몰린 가격)
    buy_wall = None
    max_buy_cnt = 0
    for item in buy_info:
        p = _num(item.get("price"))
        c = _num(item.get("count"))
        if p and p < price and c > max_buy_cnt:
            max_buy_cnt = c
            buy_wall = p

    return buy_wall, sell_wall, buy_power_ratio
    """회사 이름이 실제로 들어간 기사만 보고 (분위기, 오늘자 여부, 대표 기사)를 낸다."""
    own = [n for n in (news or []) if name and name in n["title"]]
    if not own:
        return "none", False, None
    latest = own[0]
    today = latest["datetime"][:8] == last_date.replace("-", "")
    score = 0
    for n in own[:3]:
        t = n["title"]
        score += sum(1 for w in POSITIVE_WORDS if w in t)
        score -= sum(1 for w in NEGATIVE_WORDS if w in t)
    mood = "up" if score >= 2 else ("down" if score <= -2 else "flat")
    return mood, today, latest


def _breath(atr_pct, chg, market_cap):
    """단타 호흡 — 각 종목의 성격에 맞게 1~2개 호흡에만 딱 배정해 탭 간 구분을 뚜렷하게 한다."""
    # 당일 4.5% 이상 크게 튀거나 ATR 3.8% 이상인 고변동 종목만 '오늘 승부'
    if abs(chg) >= 4.5 or atr_pct >= 3.8:
        return "today", ["today"]
    # 시총 50조 이상 대형주이거나 ATR 2.2% 이하 완만한 종목은 '일주일 / 중장기'
    if market_cap and market_cap >= 50 * 10 ** 12:
        return "week", ["week", "long"]
    if atr_pct <= 2.3 and abs(chg) < 2.0:
        return "week", ["week", "long"]
    # 그 외 2~4%대 일반 등락/변동성은 '며칠 단타'
    return "days", ["days"]


BREATH_LABEL = {
    "today": "오늘 승부",
    "days": "며칠 단타",
    "week": "일주일",
    "long": "중장기",
}


def build_card(code, quote=None, chart=None, integration=None, news=None, rank_tag=None, asking=None, macro=None):
    quote = quote or {}
    chart = chart or []
    integration = integration or {}
    news = news or []
    asking = asking or {}
    macro = macro or {"nasdaq": 0.0, "sox": 0.0, "dji": 0.0}
    dart = _dart_rows(code)
    dart_ok = os.path.exists(DART_DB)

    name = quote.get("stockName") or integration.get("stockName") or code
    ex = (quote.get("stockExchangeType") or {}).get("code") or ""
    market = "KOSPI" if ex == "KS" else ("KOSDAQ" if ex == "KQ" else "")
    info = _info_map(integration)
    flows = _flows(integration)

    price, live_chg, live_value, status, has_session = _quote_state(quote)

    closes = [r["close"] for r in chart]
    last_date = chart[-1]["date"] if chart else ""
    if price is None:
        price = closes[-1] if closes else 0

    # 등락률: 장중이면 실시간, 장 시작 전이면 직전 거래일 등락률
    if has_session:
        chg = live_chg
        basis = "오늘"
    else:
        if len(closes) >= 2:
            chg = (closes[-1] / closes[-2] - 1) * 100
        else:
            chg = live_chg
        basis = "직전 거래일"

    if has_session and live_value:
        trade_value = live_value
    elif chart:
        trade_value = chart[-1]["close"] * chart[-1]["vol"]
    else:
        trade_value = None

    # 3개월 고저·변동성·과거 탄성 백테스트
    q3 = chart[-64:] if len(chart) >= 64 else chart
    high3m = max((r["high"] for r in q3), default=price)
    low3m = min((r["low"] for r in q3), default=price)
    span = max(high3m - low3m, 1)
    pos3m = max(0.0, min(1.0, (price - low3m) / span))

    recent = chart[-10:] if len(chart) >= 10 else chart
    trs = [
        (r["high"] - r["low"]) / r["close"] * 100
        for r in recent
        if r["close"] > 0
    ]
    atr_pct = statistics.fmean(trs) if trs else 2.0
    rets = []
    for i in range(1, len(recent)):
        if recent[i - 1]["close"] > 0:
            rets.append((recent[i]["close"] / recent[i - 1]["close"] - 1) * 100)
    vol10 = statistics.pstdev(rets) if len(rets) > 1 else atr_pct / 1.5

    low3d = min((r["low"] for r in chart[-3:]), default=price)
    high5d = max((r["high"] for r in chart[-5:]), default=price)
    low10 = min((r["low"] for r in chart[-10:]), default=price)
    high10 = max((r["high"] for r in chart[-10:]), default=price)
    avg_vol = statistics.fmean([r["vol"] for r in recent[:-1]]) if len(recent) > 1 else 0
    vol_ratio = (chart[-1]["vol"] / avg_vol) if (chart and avg_vol > 0) else None

    market_cap = _num(info.get("marketValue"))
    mood, news_today, latest_news = _news_sentiment(news, name, last_date)
    bt = _analyze_backtest(chart)
    buy_wall, sell_wall, buy_power_ratio = _parse_orderbook_walls(asking, price)

    # 금감원 DART 공식 공시 — 최근 3영업일 주요 공시
    _bd3 = _business_days_back(3)[-1].strftime("%Y%m%d")
    _dart3 = [r for r in dart if r["rcept_dt"] >= _bd3 and r["weight"] == "major"]
    _dart_bad = any(r["kind"] == "bad" for r in _dart3)
    _dart_good = any(r["kind"] == "good" for r in _dart3)

    # ---- 1단계: 4가지 무조건 차단 룰
    blocked_reason = None
    if _dart_bad:
        blocked_reason = "최근 3영업일 내 악재성 DART 공시 발생"
    elif chg >= 15.0 or pos3m >= 0.94:
        blocked_reason = "당일 과열(+15%↑) 또는 3개월 최고점 추격 구간"
    elif trade_value is not None and trade_value < 10_000_000_000:
        blocked_reason = "거래대금 100억 미만으로 단타 유동성 부족"
    elif asking and buy_power_ratio <= 0.33:
        blocked_reason = "호가창 매도 잔량이 매수 잔량의 3배 이상 압도"

    # ---- 2단계: 100점 만점 정량 채점표
    # 1) 호가·거래량 힘 (30점)
    if asking:
        p_ob = 15 if buy_power_ratio >= 1.2 else (10 if buy_power_ratio >= 0.85 else (5 if buy_power_ratio >= 0.6 else 2))
    else:
        p_ob = 8
    if vol_ratio is None:
        p_vol = 7
    elif vol_ratio >= 1.8:
        p_vol = 15
    elif vol_ratio >= 1.1:
        p_vol = 11
    elif vol_ratio >= 0.7:
        p_vol = 6
    else:
        p_vol = 2
    s_power = p_ob + p_vol  # 30점

    # 2) 외인·기관 수급 (20점)
    fv, ov = flows["foreign"], flows["organ"]
    if fv is not None and ov is not None:
        if fv > 0 and ov > 0:
            s_flow = 20
        elif fv > 0 or ov > 0:
            s_flow = 12
        elif fv < 0 and ov < 0:
            s_flow = 2
        else:
            s_flow = 8
    elif (fv or 0) > 0 or (ov or 0) > 0:
        s_flow = 13
    else:
        s_flow = 8

    # 3) 과거 탄성 백테스트 + 위치 (20점)
    s_bt = 10 if bt["win_rate"] >= 60 else (6 if bt["win_rate"] >= 45 else 3)
    s_pos = 10 if pos3m <= 0.45 else (6 if pos3m <= 0.75 else 2)
    s_hist = s_bt + s_pos

    # 4) 해외·거시 환경 (15점)
    is_semi = code in ("005930", "000660", "042700", "403870", "058470")
    ref_us = macro.get("sox", 0.0) if is_semi else macro.get("nasdaq", 0.0)
    ref_name = "필라델피아 반도체" if is_semi else "나스닥"
    if ref_us >= 0.5:
        s_macro = 15
    elif ref_us >= -1.0:
        s_macro = 10
    elif ref_us >= -2.5:
        s_macro = 5
    else:
        s_macro = 2

    # 5) 공시·뉴스 재료 (15점)
    if _dart_good or mood == "up":
        s_news = 15
    elif _dart_bad or mood == "down":
        s_news = 1
    else:
        s_news = 8

    score_100 = s_power + s_flow + s_hist + s_macro + s_news

    if blocked_reason:
        tone = "red"
    elif score_100 >= 70:
        tone = "green"
    elif score_100 >= 50:
        tone = "amber"
    else:
        tone = "red"

    breath, modes = _breath(atr_pct, chg, market_cap)

    # ---- 3단계: 호가벽 + 매물대 + 과거 탄성 기반 타점 결정
    atr_won = price * atr_pct / 100
    # 매수가: 두꺼운 매수벽 1틱 위를 최우선, 없으면 3일 저점/눌림목
    if tone == "red":
        buy = snap(max(low3m * 1.02, price - 2.0 * atr_won), "down")
        if buy >= price * 0.97:
            buy = snap(price * 0.95, "down")
    else:
        if buy_wall and price * 0.96 <= buy_wall < price * 0.996:
            buy = snap(buy_wall + tick_size(buy_wall), "up")
        else:
            cand = price - 0.35 * atr_won
            if cand < low3d:
                cand = max(low3d * 0.998, min(low3d, price * 0.99))
            buy = snap(cand, "down")
        if buy >= price:
            buy = snap(price - max(tick_size(price), price * 0.004), "down")
    if buy <= 0:
        buy = snap(price, "down")

    # 목표가: 오늘 승부는 현실적 당일 상단(매도벽 직전 / 5일 고점 / 과거 폭발 평균의 70%)
    if breath == "today":
        peak_cap = price * (1 + max(0.018, min(0.055, (bt["avg_peak_pct"] * 0.7) / 100)))
        atr_cap = price + max(atr_won * 0.95, price * 0.022)
        sell_cand = min(peak_cap, atr_cap)
        if high5d > price * 1.015:
            sell_cand = min(sell_cand, high5d * 0.995)
        if sell_wall and buy * 1.018 <= sell_wall <= sell_cand * 1.015:
            sell_cand = sell_wall - tick_size(sell_wall)
    else:
        sell_cand = price + max(1.4 * atr_won, price * 0.03)
        if high10 > price * 1.02:
            sell_cand = min(sell_cand, high10 * 0.995)
        if sell_wall and buy * 1.022 <= sell_wall <= sell_cand * 1.02:
            sell_cand = sell_wall - tick_size(sell_wall)

    if sell_cand <= buy * 1.012:
        sell_cand = buy * 1.022
    sell = snap(sell_cand, "up")

    # 손절선: 매수벽 1틱 아래 또는 3일 저점 이탈
    if buy_wall and buy_wall <= buy:
        stop_base = min(buy_wall - tick_size(buy_wall), buy * 0.98)
    else:
        stop_base = min(low3d * 0.99, buy * 0.978)
    stop = snap(stop_base, "down")
    if stop >= buy:
        stop = snap(buy * 0.975, "down")

    guard = snap(min(buy * 0.995, (buy + stop) / 2), "down")
    if guard <= stop or guard >= buy:
        guard = snap(stop * 1.005, "up")

    # ---- 수수료/손익비 자동 강등 검증 (먹을 폭 < 1.8% 또는 손익비 < 1.5:1)
    exp_gain_pct = (sell - buy) / buy * 100 if buy else 0
    risk_pct = (buy - stop) / buy * 100 if buy else 1
    rr_ratio = (sell - buy) / max(buy - stop, 1)
    downgrade_note = None
    if tone == "green":
        if exp_gain_pct < 1.8:
            tone = "amber"
            downgrade_note = f"기대수익(+{exp_gain_pct:.1f}%)이 1.8% 미만이라 관망으로 낮췄어요"
        elif rr_ratio < 1.5:
            tone = "amber"
            downgrade_note = f"손익비({rr_ratio:.1f}:1)가 1.5 미만이라 관망으로 낮췄어요"

    sell_pct = (sell / price - 1) * 100 if price else 0
    buy_pct = (buy / price - 1) * 100 if price else 0
    pos_pct = round(pos3m * 100)

    flow_txt = ""
    if flows["foreign"] is not None or flows["organ"] is not None:
        flow_txt = (
            f"외국인 {_big(flows['foreign'] or 0)}, 기관 {_big(flows['organ'] or 0)}"
            f" (최근 {flows['days']}거래일 누적)"
        )
    flow_sentence = flow_txt or "수급 자료는 아직 확인되지 않았어요"
    macro_note = f"{ref_name} {ref_us:+.1f}%"
    ob_note = f"호가 매수비 {buy_power_ratio:.1f}배" + (f" · 매수벽 {_fmt(buy_wall)}" if buy_wall else "")
    bt_note = f"과거 거래폭발 승률 {bt['win_rate']:.0f}%({bt['samples']}회)"

    # ---- 지금 왜 이 주가인지 한눈에 보는 원인 해설 (실제 데이터 기반)
    reasons = []
    if chg >= 2.0:
        v_txt = f"거래량이 평소의 {vol_ratio:.1f}배로 몰리며 " if (vol_ratio and vol_ratio >= 1.3) else ""
        reasons.append(f"{v_txt}{basis} {chg:+.1f}% 강세를 보이고 있어요.")
    elif chg <= -2.0:
        us_txt = f"간밤 {ref_name}({ref_us:+.1f}%) 약세 영향과 맞물려 " if ref_us <= -1.0 else ""
        reasons.append(f"{us_txt}{basis} {chg:+.1f}% 조정을 받고 있어요.")
    else:
        reasons.append(f"{basis} {chg:+.1f}%로 큰 쏠림 없이 숨을 고르는 중이에요.")

    if fv is not None and ov is not None:
        if fv > 0 and ov > 0:
            reasons.append(f"외국인({_big(fv)})·기관({_big(ov)})이 함께 순매수하며 주가를 받치고 있고,")
        elif fv < 0 and ov < 0:
            reasons.append(f"외국인({_big(fv)})·기관({_big(ov)}) 양쪽에서 매도 물량이 나오고 있고,")
        else:
            buyer = f"외국인({_big(fv)})" if fv > ov else f"기관({_big(ov)})"
            seller = f"기관({_big(ov)})" if fv > ov else f"외국인({_big(fv)})"
            reasons.append(f"{buyer}은 사고 {seller}은 팔며 수급이 엇갈리고 있고,")

    if asking:
        if buy_power_ratio >= 1.2:
            reasons.append(f"호가창은 매수 잔량이 매도보다 {buy_power_ratio:.1f}배 많아 아래서 받치는 힘이 강해요.")
        elif buy_power_ratio <= 0.7:
            reasons.append(f"호가창은 위쪽 매도 물량이 많아(매수비 {buy_power_ratio:.1f}배) 바로 치고 오르기엔 무거운 편이에요.")
        else:
            reasons.append("호가창 매수·매도 세력은 비교적 팽팽한 상태예요.")

    if _dart3:
        reasons.append(f"최근 DART 공시('{_dart3[0]['report_nm'][:28]}')가 반영된 구간이에요.")
    elif latest_news and news_today:
        reasons.append(f"오늘 뉴스('{latest_news['title'][:28]}')가 시장 심리에 영향을 주고 있어요.")
    else:
        reasons.append(f"현재 주가는 최근 3개월 범위({_fmt(low3m)}~{_fmt(high3m)}원) 중 {pos_pct}% 위치에 있어요.")

    why_price = " ".join(reasons)

    # ---- 카드 문구
    if tone == "green":
        tag = f"종합 {score_100}점 · 손익비 {rr_ratio:.1f}:1"
        if rank_tag:
            tag = f"{rank_tag} · {score_100}점"
        verdict_title = f"🟢 {_fmt(buy)}원 부근 매수 · 목표 {_fmt(sell)}원 (+{exp_gain_pct:.1f}%)"
        verdict_desc = (
            f"100점 중 {score_100}점 ({macro_note} · {ob_note} · {bt_note}). "
            f"{flow_sentence}."
        )
        short = f"👉 {_fmt(buy)}원 근처 매수 · 목표 {_fmt(sell)}원"
        plan = [
            {
                "label": "🛒 살 가격 (매수 추천)",
                "price": f"{_fmt(buy)}원 근처",
                "color": "var(--green)",
                "why": (
                    f"최근 사흘 사이 가장 낮았던 게 {_fmt(low3d)}원이에요. "
                    f"{_fmt(buy)}원은 지금보다 {abs(buy_pct):.1f}% 낮은 자리이면서 "
                    f"최근 바닥을 크게 벗어나지 않아, 여기서 담으면 물릴 위험이 적어요."
                    if buy >= low3d
                    else f"최근 사흘 사이 가장 낮았던 게 {_fmt(low3d)}원인데, "
                    f"{_fmt(buy)}원은 그 바닥을 살짝 밑도는 자리예요. "
                    f"지금보다 {abs(buy_pct):.1f}% 싸게 담는 셈이니 여기까지만 기다려 보세요."
                ),
            },
            {
                "label": "🎯 팔 가격 (목표 익절)",
                "price": f"{_fmt(sell)}원 근처 (+{sell_pct:.1f}%)",
                "color": "var(--up)",
                "why": (
                    f"요즘 하루 평균 출렁임이 {atr_pct:.1f}%라 한 번 튀면 여기까지는 갑니다. "
                    f"지난 2주 가장 높았던 {_fmt(high10)}원 아래에서 미리 챙기는 게 깔끔해요."
                ),
            },
            {
                "label": "🛡️ 버틸 가격 (지지선)",
                "price": f"{_fmt(guard)}원 위",
                "color": "var(--text)",
                "why": (
                    f"지난 10일 중 제일 낮았던 게 {_fmt(low10)}원이에요. "
                    f"장중에 흔들려도 이 위에서 버티면 아직 힘이 살아 있는 거라 팔지 마세요."
                ),
            },
            {
                "label": "🚨 도망갈 가격 (손절선)",
                "price": f"{_fmt(stop)}원 깨질 때",
                "color": "var(--red)",
                "why": (
                    f"{_fmt(stop)}원이 깨지면 사흘 바닥이 무너지는 거예요. "
                    f"큰손들도 여기서 발을 빼니 미련 없이 정리하세요."
                ),
            },
        ]
    elif tone == "red":
        tag = f"주의 {score_100}점"
        if blocked_reason:
            tag = f"차단 · {blocked_reason[:14]}"
        verdict_title = f"🔴 지금은 참으세요 ({blocked_reason or f'종합 {score_100}점 미달'})"
        if blocked_reason:
            why_not = blocked_reason
        elif fv is not None and ov is not None and fv < 0 and ov < 0:
            why_not = f"외국인 {_big(fv)}·기관 {_big(ov)}로 큰손들이 다 같이 팔고 있어요"
        elif chg >= 5:
            why_not = f"하루에 {chg:+.1f}%나 올라 3개월 범위의 위 {100 - pos_pct}% 자리까지 왔어요"
        else:
            why_not = f"3개월 최고가 {_fmt(high3m)}원에서 머리가 무거운 자리예요"
        verdict_desc = (
            f"{why_not}. 여기서 사면 오른 사람 물량을 비싸게 떠안는 셈이에요. "
            f"이미 갖고 계시면 {_fmt(sell)}원 위에서 절반 이상 정리하세요."
        )
        short = f"👉 매수 금지 · 사고 싶으면 {_fmt(buy)}원까지 대기"
        plan = [
            {
                "label": "🛒 살 가격 (대기 가격)",
                "price": f"{_fmt(buy)}원 근처까지 대기",
                "color": "var(--text-sub)",
                "why": (
                    f"지금 {_fmt(price)}원은 3개월 최고 {_fmt(high3m)}원의 "
                    f"{pos_pct}% 자리예요. 여기서 사면 오른 사람 물량을 비싸게 떠안는 셈이라, "
                    f"{_fmt(buy)}원까지 빠지면 그때 보세요."
                ),
            },
            {
                "label": "🎯 이미 갖고 있다면 (매도)",
                "price": f"{_fmt(sell)}원 위에서 정리",
                "color": "var(--up)",
                "why": (
                    f"{flow_sentence}. "
                    f"오르는 힘이 약해지면 하루 만에 되돌릴 수 있으니 수익일 때 챙기세요."
                ),
            },
            {
                "label": "🚨 도망갈 가격 (손절선)",
                "price": f"{_fmt(stop)}원 깨질 때",
                "color": "var(--red)",
                "why": (
                    f"최근 바닥이 {_fmt(low3d)}원이었어요. "
                    f"{_fmt(stop)}원이 깨지면 그 바닥이 무너지는 것이라 빠르게 빠질 수 있어요."
                ),
            },
        ]
    else:
        tag = f"종합 {score_100}점 · 관망"
        if rank_tag:
            tag = f"{rank_tag} · {score_100}점"
        verdict_title = f"🟡 {_fmt(buy)}원 눌림 대기 ({downgrade_note or f'종합 {score_100}점'})"
        verdict_desc = (
            f"{macro_note} · {ob_note} · {bt_note}. "
            f"{flow_sentence}."
        )
        short = f"👉 신규 매수 보류 · {_fmt(buy)}원 근처에서 검토"
        plan = [
            {
                "label": "🛒 살 가격 (기다릴 자리)",
                "price": f"{_fmt(buy)}원 근처",
                "color": "var(--text-sub)",
                "why": (
                    f"{_fmt(buy)}원은 지금보다 {abs(buy_pct):.1f}% 낮은 자리로, "
                    f"최근 사흘 바닥 {_fmt(low3d)}원과 지금 사이예요. "
                    f"여기까지 눌리면 오늘 움직임을 다 토해낸 자리라 다시 올라갈 여지가 생겨요."
                ),
            },
            {
                "label": "🎯 갖고 있다면 팔 가격",
                "price": f"{_fmt(sell)}원 근처 (+{sell_pct:.1f}%)",
                "color": "var(--up)",
                "why": (
                    f"지난 2주 최고가 {_fmt(high10)}원 아래예요. "
                    f"여기서 절반은 수익 확정해 두셔야 뒤통수를 안 맞아요."
                ),
            },
            {
                "label": "🛡️ 버틸 가격 (나머지 절반)",
                "price": f"{_fmt(guard)}원 위",
                "color": "var(--text)",
                "why": (
                    f"지난 10일 최저가 {_fmt(low10)}원, 손절선이 {_fmt(stop)}원이에요. "
                    f"{_fmt(guard)}원 위에서 버티면 남은 절반은 더 들고 가 볼 만합니다."
                ),
            },
            {
                "label": "🚨 도망갈 가격 (손절선)",
                "price": f"{_fmt(stop)}원 깨질 때",
                "color": "var(--red)",
                "why": (
                    f"사흘 바닥이 깨지는 자리예요. 여기서는 미련 없이 정리하고 "
                    f"다시 {_fmt(buy)}원 부근을 보는 게 낫습니다."
                ),
            },
        ]

    # ---- OX 체크 3개 (전부 실제 데이터)
    c1_dart = _dart_check(dart, dart_ok, _dart_age_days())
    if c1_dart:
        c1 = c1_dart
    elif mood == "up":
        c1 = ("O", "o", f"네 · {latest_news['office']} '{(latest_news['title'] or '')[:34]}'")
    elif mood == "down":
        c1 = ("X", "x", f"아니요 · {latest_news['office']} '{(latest_news['title'] or '')[:34]}'")
    elif mood == "flat":
        c1 = ("?", "q", f"반반 · {latest_news['office']} '{(latest_news['title'] or '')[:32]}'")
    else:
        c1 = ("?", "q", "회사 이름이 든 새 기사가 아직 없어요 · 소문만으로는 사지 마세요")

    if flows["foreign"] is None and flows["organ"] is None:
        c2 = ("?", "q", "확인 안 됨 · 수급 자료를 못 받았어요")
    elif (flows["foreign"] or 0) > 0 and (flows["organ"] or 0) > 0:
        c2 = ("O", "o", f"네 · 외국인 {_big(flows['foreign'])}, 기관 {_big(flows['organ'])} 순매수")
    elif (flows["foreign"] or 0) < 0 and (flows["organ"] or 0) < 0:
        c2 = ("X", "x", f"아니요 · 외국인 {_big(flows['foreign'])}, 기관 {_big(flows['organ'])} 순매도")
    else:
        who = "외국인" if (flows["foreign"] or 0) > (flows["organ"] or 0) else "기관"
        c2 = (
            "?",
            "q",
            f"엇갈림 · 외국인 {_big(flows['foreign'] or 0)}, 기관 {_big(flows['organ'] or 0)}, {who}만 사는 중",
        )

    if vol_ratio is None:
        c3 = ("?", "q", f"자료 부족 · 거래량 비교가 안 돼요(3개월 {pos_pct}% 자리)")
    elif vol_ratio >= 1.2:
        c3 = (
            "O",
            "o",
            f"네 · 평소의 {vol_ratio:.1f}배({_value_kr(trade_value)})라 원할 때 바로 팔 수 있어요",
        )
    elif vol_ratio >= 0.7:
        c3 = ("?", "q", f"보통 · 평소의 {vol_ratio:.1f}배({_value_kr(trade_value)}) 정도예요")
    else:
        c3 = (
            "X",
            "x",
            f"아니요 · 평소의 {vol_ratio:.1f}배뿐이라({_value_kr(trade_value)}) 팔 때 밀릴 수 있어요",
        )

    pts = [int(round(c)) for c in closes[-8:]] or [int(price)]
    own_news = [n for n in news if name and name in n["title"]][:3]
    news_payload = [
        {
            "title": n["title"],
            "office": n["office"],
            "time": f"{n['datetime'][4:6]}/{n['datetime'][6:8]}"
            if len(n["datetime"]) >= 8
            else "",
            "link": n["link"],
        }
        for n in own_news
    ]

    def _make_horizon(h_key):
        if h_key == breath:
            hb, hs, hst = int(buy), int(sell), int(stop)
        elif h_key == "today":
            if tone == "red":
                hb = snap(max(low3m * 1.02, price - 1.5 * atr_won), "down")
            elif buy_wall and price * 0.96 <= buy_wall < price * 0.996:
                hb = snap(buy_wall + tick_size(buy_wall), "up")
            else:
                cand_b = price - 0.35 * atr_won
                if cand_b < low3d:
                    cand_b = max(low3d * 0.998, min(low3d, price * 0.99))
                hb = snap(cand_b, "down")
            if hb >= price:
                hb = snap(price - max(tick_size(price), price * 0.004), "down")
            if hb <= 0:
                hb = snap(price, "down")
            peak_cap = price * (1 + max(0.018, min(0.055, (bt["avg_peak_pct"] * 0.7) / 100)))
            atr_cap = price + max(atr_won * 0.95, price * 0.022)
            sc = min(peak_cap, atr_cap)
            if high5d > price * 1.015:
                sc = min(sc, high5d * 0.995)
            if sell_wall and hb * 1.018 <= sell_wall <= sc * 1.015:
                sc = sell_wall - tick_size(sell_wall)
            if sc <= hb * 1.012:
                sc = hb * 1.022
            hs = snap(sc, "up")
            if buy_wall and buy_wall <= hb:
                sb = min(buy_wall - tick_size(buy_wall), hb * 0.98)
            else:
                sb = min(low3d * 0.99, hb * 0.978)
            hst = snap(sb, "down")
            if hst >= hb:
                hst = snap(hb * 0.975, "down")
        elif h_key == "days":
            hb = snap(max(low3m * 1.015, min(price * 0.992, price - 0.55 * atr_won)), "down")
            if hb <= 0:
                hb = snap(price * 0.985, "down")
            sc = price + max(1.45 * atr_won, price * 0.032)
            if high10 > price * 1.025:
                sc = min(sc, high10 * 0.995)
            if sell_wall and hb * 1.024 <= sell_wall <= sc * 1.02:
                sc = sell_wall - tick_size(sell_wall)
            if sc <= hb * 1.025:
                sc = hb * 1.032
            hs = snap(sc, "up")
            hst = snap(min(low3d * 0.985, hb * 0.968), "down")
            if hst >= hb:
                hst = snap(hb * 0.965, "down")
        else:  # week
            hb = snap(max(low3m * 1.01, min(price * 0.985, price - 0.95 * atr_won)), "down")
            if hb <= 0:
                hb = snap(price * 0.975, "down")
            high20 = max((r["high"] for r in chart[-20:]), default=high10)
            sc = price + max(2.3 * atr_won, price * 0.052)
            if high20 > price * 1.04:
                sc = min(sc, high20 * 0.995)
            if sc <= hb * 1.045:
                sc = hb * 1.055
            hs = snap(sc, "up")
            hst = snap(min(low3d * 0.972, hb * 0.95), "down")
            if hst >= hb:
                hst = snap(hb * 0.945, "down")
        g_pct = round((hs - hb) / hb * 100, 1) if hb else 0.0
        r_pct = round((hb - hst) / hb * 100, 1) if hb else 0.0
        rr_val = round((hs - hb) / max(hb - hst, 1), 1)
        return {
            "buy": int(hb),
            "target": int(hs),
            "stop": int(hst),
            "gainPct": g_pct,
            "riskPct": r_pct,
            "rr": rr_val,
        }

    horizons_map = {
        "today": _make_horizon("today"),
        "days": _make_horizon("days"),
        "week": _make_horizon("week"),
    }

    return {
        "code": code,
        "name": name,
        "market": market,
        "price": f"{_fmt(price)}원",
        "chg": f"{chg:+.1f}%",
        "isUp": chg >= 0,
        "tone": tone,
        "score": score_100,
        "tag": tag,
        "recommended": tone == "green",
        "modes": modes,
        "defaultHorizon": breath if breath in ("today", "days", "week") else "days",
        "horizons": horizons_map,
        "shortOrder": short,
        "verdictTitle": verdict_title,
        "verdictDesc": verdict_desc,
        "whyPrice": why_price,
        "chart": {
            "pts": pts,
            "buy": int(buy),
            "sell": int(sell),
            "stop": int(stop),
        },
        "plan": plan,
        "checks": [
            {"mark": c1[0], "cls": c1[1], "q": "회사가 직접 낸 발표가 있나요? (금감원 DART 공시)", "a": c1[2]},
            {"mark": c2[0], "cls": c2[1], "q": "큰손(외국인·기관)도 같이 사고 있나요?", "a": c2[2]},
            {"mark": c3[0], "cls": c3[1], "q": "팔 때 물량 받아줄 만큼 거래가 활발한가요?", "a": c3[2]},
        ],
        "meta": {
            "market": market,
            "basis": basis,
            "pos3m": pos_pct,
            "high3m": _fmt(high3m),
            "low3m": _fmt(low3m),
            "atr": round(atr_pct, 1),
            "vol10": round(vol10, 1),
            "value": _value_kr(trade_value),
            "flow": flow_txt,
            "news": news_payload,
            "dart": _dart_view(dart),
            "dartAsOf": _dart_synced_label(),
            "dartScanned": dart_ok,
            "lastDate": last_date,
            "source": "네이버 금융",
        },
        "_rank": {
            "chg": round(chg, 2),
            "value": trade_value or 0,
            "pos3m": pos3m,
        },
    }


# ----------------------------------------------------------------- load ---

def _cards_for(codes, quotes=None):
    quotes = quotes if quotes is not None else fetch_quotes(codes)
    macro = fetch_us_macro()
    charts = {}
    integs = {}
    news = {}
    askings = {}

    def one(code):
        return fetch_chart(code), fetch_integration(code), fetch_news(code), fetch_asking_price(code)

    with ThreadPoolExecutor(max_workers=10) as ex:
        futures = {code: ex.submit(one, code) for code in codes}
        for code, fut in futures.items():
            try:
                charts[code], integs[code], news[code], askings[code] = fut.result()
            except Exception:
                charts[code], integs[code], news[code], askings[code] = [], {}, [], {}

    return [
        build_card(c, quotes.get(c), charts.get(c), integs.get(c), news.get(c), asking=askings.get(c), macro=macro)
        for c in codes
    ]


def _pick_codes(rows):
    """당일 상승·거래 상위 + 대표 종목으로 8개를 고른다."""
    rows = [r for r in rows if r["value"] > 0]
    if not rows:
        return POOL[:CARD_COUNT]
    vals = sorted(r["value"] for r in rows)
    median = vals[len(vals) // 2]
    by_val = sorted(rows, key=lambda r: r["value"], reverse=True)

    picks = []

    def add(code):
        if code and code not in picks:
            picks.append(code)

    gainers = [r for r in by_val if r["chg"] > 0][:3]
    movers = sorted(
        [r for r in rows if r["value"] >= median * 0.3],
        key=lambda r: r["chg"],
        reverse=True,
    )[:2]
    for r in gainers:
        add(r["code"])
    for r in movers:
        add(r["code"])
    for c in REPRESENTATIVES:
        add(c)
    for r in by_val:
        if len(picks) >= CARD_COUNT:
            break
        add(r["code"])
    return picks[:CARD_COUNT]


def build_load():
    universe = fetch_dynamic_universe()
    quotes = fetch_quotes(universe)
    charts = {}

    def chart_job(code):
        return code, fetch_chart(code)

    with ThreadPoolExecutor(max_workers=18) as ex:
        for code, rows in ex.map(chart_job, universe):
            charts[code] = rows

    rows = []
    for code in universe:
        q = quotes.get(code)
        if not q:
            continue
        price, chg, value, status, has_session = _quote_state(q)
        chart = charts.get(code) or []
        if not has_session:
            if len(chart) >= 2:
                prev, last = chart[-2]["close"], chart[-1]["close"]
                if prev:
                    chg = (last / prev - 1) * 100
                price = last
            if chart:
                value = chart[-1]["close"] * chart[-1]["vol"]
        if not price:
            continue
        rows.append({"code": code, "price": price, "chg": chg or 0.0, "value": value or 0})

    picked = _pick_codes(rows)
    rank_map = {r["code"]: r for r in rows}
    top3 = set(
        r["code"] for r in sorted(rows, key=lambda x: x["value"], reverse=True)[:3]
    )

    cards = []
    codes = [c for c in picked if c in quotes]
    macro = fetch_us_macro()
    integs = {}
    news = {}
    askings = {}

    def extra(code):
        return fetch_integration(code), fetch_news(code), fetch_asking_price(code)

    with ThreadPoolExecutor(max_workers=10) as ex:
        futures = {c: ex.submit(extra, c) for c in codes}
        for c, fut in futures.items():
            try:
                integs[c], news[c], askings[c] = fut.result()
            except Exception:
                integs[c], news[c], askings[c] = {}, [], {}

    for code in codes:
        r = rank_map.get(code, {})
        tag = None
        if r.get("chg", 0) >= 4:
            tag = "🔥 오늘 급등"
        elif code in REPRESENTATIVES:
            tag = "🏛 대표 종목"
        elif code in top3:
            tag = "💰 거래 상위"
        card = build_card(
            code, quotes.get(code), charts.get(code), integs.get(code), news.get(code), tag,
            asking=askings.get(code), macro=macro
        )
        cards.append(card)

    # 억지로 추천을 채우지 않고, 실제 70점 이상 + 손익비 통과한 종목만 추천 유지

    has_session = any(_quote_state(quotes[c])[4] for c in codes)
    last_dates = [c["meta"]["lastDate"] for c in cards if c["meta"]["lastDate"]]
    last_date = max(last_dates) if last_dates else ""
    if last_date:
        pretty = f"{last_date[4:6]}/{last_date[6:8]}"
    else:
        pretty = "-"

    if has_session:
        session_label = f"장중 실시간 시세 · 네이버 금융"
    else:
        session_label = f"장 시작 전 · {pretty} 종가 기준 · 네이버 금융"

    for c in cards:
        c.pop("_rank", None)

    return {
        "stocks": cards,
        "meta": {
            "session": "live" if has_session else "preopen",
            "sessionLabel": session_label,
            "asOf": f"{last_date[:4]}-{last_date[4:6]}-{last_date[6:8]}" if last_date else "",
            "universe": len(universe),
            "source": "네이버 금융 (코스피·코스닥 전체 스캔)",
        },
    }


# ---------------------------------------------------------------- routes ---

@app.get("/api/load")
def load():
    def _resp(payload, ttl=60):
        r = jsonify(**payload)
        r.headers["Cache-Control"] = f"public, s-maxage={ttl}, stale-while-revalidate=240"
        return r

    cached, age = cache_get("load_v5")
    if cached and age is not None and age < CACHE_TTL:
        return _resp(cached)
    try:
        fresh = build_load()
        if fresh.get("stocks"):
            cache_put("load_v5", fresh)
            return _resp(fresh)
    except Exception as exc:  # 네트워크 장애 등 — 있던 자료라도 돌려준다
        app.logger.warning("load build failed: %s", exc)
    if cached:
        return _resp(cached, ttl=15)
    return jsonify(stocks=[], meta={"session": "unknown", "sessionLabel": "시세를 불러오지 못했어요", "asOf": "", "universe": 0, "source": "네이버 금융"})


@app.get("/api/analyze")
def analyze():
    q = (request.args.get("q") or "").strip()
    if not q:
        return jsonify(error="종목명이나 종목코드를 넣어 주세요", matches=[], stock=None)

    matches = []
    code = None
    if q.isdigit() and len(q) == 6:
        code = q
        matches = [{"code": q, "name": "", "market": ""}]
    else:
        matches = search_stocks(q, 5)
        if matches:
            code = matches[0]["code"]
    if not code:
        return jsonify(query=q, matches=[], stock=None, error="그런 종목을 못 찾았어요")

    key = f"card:{code}"
    cached, age = cache_get(key)
    if cached and age is not None and age < CACHE_TTL:
        if matches and matches[0].get("name"):
            cached["name"] = cached.get("name") or matches[0]["name"]
        return jsonify(query=q, matches=matches[:5], stock=cached)

    try:
        codes = [code]
        quotes = fetch_quotes(codes)
        if code not in quotes:
            return jsonify(query=q, matches=matches, stock=None, error="시세를 못 받았어요")
        chart = fetch_chart(code)
        integ = fetch_integration(code)
        news = fetch_news(code)
        card = build_card(code, quotes[code], chart, integ, news, "🔎 실시간 조회")
        card.pop("_rank", None)
        if not card.get("name") and matches:
            card["name"] = matches[0].get("name") or code
        if matches and not matches[0].get("name"):
            matches[0]["name"] = card["name"]
            matches[0]["market"] = card.get("market", "")
        cache_put(key, card)
        return jsonify(query=q, matches=matches[:5], stock=card)
    except Exception as exc:
        app.logger.warning("analyze failed: %s", exc)
        if cached:
            return jsonify(query=q, matches=matches, stock=cached, stale=True)
        return jsonify(query=q, matches=matches, stock=None, error="조회 중 문제가 생겼어요")


def fetch_minute_chart(code, tf=5):
    """네이버 fchart 1분봉 데이터를 받아 tf(1/5/15/30/60)분 단위로 묶어 반환한다."""
    tf = tf if tf in (1, 5, 15, 30, 60) else 5
    cache_key = f"min1:{code}"
    raw_rows, age = cache_get(cache_key)
    if raw_rows is None or age is None or age >= 20:
        url = f"https://fchart.stock.naver.com/sise.nhn?symbol={code}&timeframe=minute&count=800&requestType=0"
        r = requests.get(url, headers=UA, timeout=HTTP_TIMEOUT)
        r.raise_for_status()
        txt = r.content.decode("euc-kr", "ignore")
        items = re.findall(r'data="([^"]+)"', txt)
        parsed = []
        for it in items:
            parts = it.split("|")
            if len(parts) < 5:
                continue
            ts = parts[0]
            c_str = parts[4]
            if len(ts) != 12 or c_str == "null":
                continue
            try:
                close_v = int(float(c_str))
            except ValueError:
                continue
            parsed.append({"ts": ts, "close": close_v})
        # 최근 1200개까지만 보관
        raw_rows = parsed[-1200:]
        cache_put(cache_key, raw_rows)

    if not raw_rows:
        return {"pts": [], "times": [], "candles": [], "tf": tf, "date": ""}

    # 분봉 버킷 묶기 (같은 날짜 내 09:00 기준 tf분 간격)
    buckets = []
    cur_key = None
    cur_b = None
    for row in raw_rows:
        ts = row["ts"]
        day = ts[:8]
        hh = int(ts[8:10])
        mm = int(ts[10:12])
        total_min = hh * 60 + mm
        # 장 시작(09:00 = 540분) 기준 버킷 정렬
        slot = ((total_min - 540) // tf) * tf + 540 if total_min >= 540 else (total_min // tf) * tf
        b_hh, b_mm = divmod(max(0, slot), 60)
        b_key = f"{day}{b_hh:02d}{b_mm:02d}"
        if b_key != cur_key:
            if cur_b:
                buckets.append(cur_b)
            cur_key = b_key
            cur_b = {
                "day": day,
                "time": f"{b_hh:02d}:{b_mm:02d}",
                "open": row["close"],
                "high": row["close"],
                "low": row["close"],
                "close": row["close"],
            }
        else:
            v = row["close"]
            if v > cur_b["high"]:
                cur_b["high"] = v
            if v < cur_b["low"]:
                cur_b["low"] = v
            cur_b["close"] = v
    if cur_b:
        buckets.append(cur_b)

    # 최근 45개 봉만 전달 (1시간봉이면 며칠 치, 1분봉이면 최근 45분)
    sliced = buckets[-45:]
    last_day = sliced[-1]["day"] if sliced else ""
    return {
        "tf": tf,
        "date": last_day,
        "pts": [b["close"] for b in sliced],
        "times": [b["time"] for b in sliced],
        "candles": sliced,
    }


@app.get("/api/intraday")
def intraday():
    code = (request.args.get("code") or "").strip()
    if not code.isdigit() or len(code) != 6:
        return jsonify(error="종목코드가 올바르지 않아요", pts=[], times=[], candles=[]), 400
    try:
        tf = int(request.args.get("tf") or 5)
    except ValueError:
        tf = 5
    try:
        data = fetch_minute_chart(code, tf)
        return jsonify(code=code, **data)
    except Exception as exc:
        app.logger.warning("intraday failed: %s", exc)
        return jsonify(code=code, tf=tf, pts=[], times=[], candles=[], error="분봉을 못 불러왔어요")


@app.get("/api/health")
def health():
    return jsonify(ok=True, pool=len(POOL), time_kst=_kst_now().isoformat(timespec="seconds"))


_PUBLIC_DIR = os.path.join(_HERE, "public") if os.path.exists(os.path.join(_HERE, "public")) else os.path.join(os.path.dirname(_HERE), "public")


@app.get("/")
def serve_index():
    return send_from_directory(_PUBLIC_DIR, "index.html")


@app.get("/manifest.json")
def serve_manifest():
    return send_from_directory(_PUBLIC_DIR, "manifest.json", mimetype="application/manifest+json")


@app.get("/icon.svg")
def serve_icon():
    return send_from_directory(_PUBLIC_DIR, "icon.svg", mimetype="image/svg+xml")

