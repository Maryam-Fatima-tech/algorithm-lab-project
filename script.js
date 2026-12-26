'use strict';
const $ = s => document.querySelector(s);
const sleep = ms => new Promise(r => setTimeout(r, ms));

/* ---------- 1. Algorithm info (complexities) ---------- */
const INFO = {
  linear:   {name:'Linear Search',  type:'search', best:'O(1)',      avg:'O(n)',       worst:'O(n)',   space:'O(1)',     note:'Checks every element in order. Works on unsorted data.'},
  binary:   {name:'Binary Search',  type:'search', best:'O(1)',      avg:'O(log n)',   worst:'O(log n)',space:'O(1)',    note:'Halves the search range each step. Needs sorted data.'},
  bubble:   {name:'Bubble Sort',    type:'sort',   best:'O(n)',      avg:'O(n²)',      worst:'O(n²)',  space:'O(1)',     note:'Swaps neighbours that are out of order. Stops early if a pass makes no swaps (best case).'},
  selection:{name:'Selection Sort', type:'sort',   best:'O(n²)',     avg:'O(n²)',      worst:'O(n²)',  space:'O(1)',     note:'Finds the minimum of the unsorted part and places it at the front. Always O(n²) comparisons, few swaps.'},
  merge:    {name:'Merge Sort',     type:'sort',   best:'O(n log n)',avg:'O(n log n)', worst:'O(n log n)',space:'O(n)',  note:'Splits the array, sorts both halves, merges them. Stable. "Writes" are merge writes.'},
  quick:    {name:'Quick Sort',     type:'sort',   best:'O(n log n)',avg:'O(n log n)', worst:'O(n²)',  space:'O(log n)', note:'Partitions around a pivot (last element). Worst case happens on already sorted data.'}
};

/* ---------- 2. Algorithms as generators ----------
   Each one changes the array and yields small "events".
   The animation, the counters and the benchmark all reuse the same code. */
const C = (a, i, j) => ({t:'cmp', i, j, x:a[i], y:a[j]});

function* linear(a, t) {
  for (let i = 0; i < a.length; i++) {
    yield C(a, i, i);
    if (a[i] === t) { yield {t:'found', i}; return; }
  }
  yield {t:'miss'};
}
function* binary(a, t) {
  let lo = 0, hi = a.length - 1;
  while (lo <= hi) {
    yield {t:'range', lo, hi};
    const m = (lo + hi) >> 1;
    yield C(a, m, m);
    if (a[m] === t) { yield {t:'found', i:m}; return; }
    if (a[m] < t) lo = m + 1; else hi = m - 1;
  }
  yield {t:'miss'};
}
function* bubble(a) {
  for (let e = a.length - 1; e > 0; e--) {
    let swapped = false;
    for (let j = 0; j < e; j++) {
      yield C(a, j, j + 1);
      if (a[j] > a[j + 1]) { [a[j], a[j+1]] = [a[j+1], a[j]]; swapped = true; yield {t:'swap', i:j, j:j+1}; }
    }
    yield {t:'sorted', i:e};
    if (!swapped) return;
  }
}
function* selection(a) {
  for (let i = 0; i < a.length - 1; i++) {
    let m = i;
    for (let j = i + 1; j < a.length; j++) { yield C(a, j, m); if (a[j] < a[m]) m = j; }
    if (m !== i) { [a[i], a[m]] = [a[m], a[i]]; yield {t:'swap', i, j:m}; }
    yield {t:'sorted', i};
  }
}
function* merge(a, l = 0, r = a.length - 1) {
  if (l >= r) return;
  const m = (l + r) >> 1;
  yield* merge(a, l, m);
  yield* merge(a, m + 1, r);
  const L = a.slice(l, m + 1), R = a.slice(m + 1, r + 1);
  let i = 0, j = 0, k = l;
  while (i < L.length && j < R.length) {
    yield {t:'cmp', i:l + i, j:m + 1 + j, x:L[i], y:R[j]};
    a[k] = L[i] <= R[j] ? L[i++] : R[j++];
    yield {t:'set', i:k++};
  }
  while (i < L.length) { a[k] = L[i++]; yield {t:'set', i:k++}; }
  while (j < R.length) { a[k] = R[j++]; yield {t:'set', i:k++}; }
}
function* quick(a, lo = 0, hi = a.length - 1) {
  if (lo > hi) return;
  if (lo === hi) { yield {t:'sorted', i:lo}; return; }
  const p = a[hi]; let i = lo;
  yield {t:'pivot', i:hi};
  for (let j = lo; j < hi; j++) {
    yield C(a, j, hi);
    if (a[j] < p) { if (i !== j) { [a[i], a[j]] = [a[j], a[i]]; yield {t:'swap', i, j}; } i++; }
  }
  if (i !== hi) { [a[i], a[hi]] = [a[hi], a[i]]; yield {t:'swap', i, j:hi}; }
  yield {t:'sorted', i};
  yield* quick(a, lo, i - 1);
  yield* quick(a, i + 1, hi);
}
const ALGOS = {linear, binary, bubble, selection, merge, quick};

/* Runs an algorithm instantly (no animation) and measures it. */
function measure(key, arr, target) {
  const a = arr.slice(); let c = 0, s = 0;
  const t0 = performance.now();
  for (const e of ALGOS[key](a, target)) {
    if (e.t === 'cmp') c++; else if (e.t === 'swap' || e.t === 'set') s++;
  }
  return {time: performance.now() - t0, c, s};
}

/* ---------- 3. State + drawing ---------- */
let data = [], orig = [], mx = 1, run = null, target = NaN, mark, sortedSet, cnt;
function resetMarks() { mark = {cmp:[], swap:[], pivot:-1, found:-1, range:null}; sortedSet = new Set(); cnt = {c:0, s:0}; }
const setStatus = t => $('#status').textContent = t;

function build() {
  const b = $('#bars'); b.innerHTML = ''; b.className = data.length > 30 ? 'many' : '';
  mx = Math.max(...data);
  data.forEach(() => b.append(document.createElement('div')));
  paint();
}
function paint() {
  const kids = $('#bars').children;
  data.forEach((v, i) => {
    const e = kids[i]; let c = 'bar';
    e.style.height = (v / mx * 100) + '%'; e.textContent = v;
    if (sortedSet.has(i)) c += ' sorted';
    if (mark.range && (i < mark.range[0] || i > mark.range[1])) c += ' dim';
    if (mark.cmp.includes(i)) c += ' cmp';
    if (mark.swap.includes(i)) c += ' swap';
    if (mark.pivot === i) c += ' pivot';
    if (mark.found === i) c += ' found';
    e.className = c;
  });
  $('#cmp').textContent = cnt.c; $('#swp').textContent = cnt.s;
}
function setData(arr) {
  data = arr.slice(); orig = arr.slice(); run = null;
  resetMarks(); $('#data').value = data.join(', '); $('#time').textContent = '-';
  build();
}
const randomArray = n => Array.from({length:n}, () => 5 + Math.floor(Math.random() * 95));

let ac;
function tone(v) {
  if (!$('#snd').checked) return;
  ac = ac || new AudioContext();
  const o = ac.createOscillator(), g = ac.createGain();
  o.frequency.value = 180 + (v / mx) * 700; g.gain.value = .04;
  o.connect(g); g.connect(ac.destination); o.start();
  g.gain.exponentialRampToValueAtTime(.0001, ac.currentTime + .08); o.stop(ac.currentTime + .09);
}

function apply(e) {
  const isSearch = INFO[$('#algo').value].type === 'search';
  switch (e.t) {
    case 'cmp': mark.cmp = [e.i, e.j]; mark.swap = []; cnt.c++; tone(e.x);
      setStatus(isSearch ? `Is ${e.x} equal to ${target}?` : `Compare ${e.x} and ${e.y}`); break;
    case 'swap': mark.swap = [e.i, e.j]; mark.cmp = []; cnt.s++; tone(data[e.i]);
      setStatus(`Swap positions ${e.i} and ${e.j}`); break;
    case 'set': mark.swap = [e.i]; mark.cmp = []; cnt.s++; tone(data[e.i]);
      setStatus(`Write ${data[e.i]} to position ${e.i}`); break;
    case 'pivot': mark.pivot = e.i; setStatus(`Pivot is ${data[e.i]}`); break;
    case 'sorted': sortedSet.add(e.i); mark.pivot = -1; break;
    case 'range': mark.range = [e.lo, e.hi]; setStatus(`Search range: positions ${e.lo} to ${e.hi}`); break;
    case 'found': mark.found = e.i; mark.cmp = []; setStatus(`Found ${target} at position ${e.i}`); break;
    case 'miss': mark.cmp = []; setStatus(`${target} is not in the array`); break;
  }
  paint();
}

/* ---------- 4. Controls ---------- */
function prepare() {
  const k = $('#algo').value;
  if (INFO[k].type === 'search') {
    target = parseFloat($('#target').value);
    if (!Number.isFinite(target)) { setStatus('Enter a search target first.'); return false; }
    if (k === 'binary' && data.some((v, i) => i && v < data[i - 1])) {
      data.sort((a, b) => a - b); orig = data.slice(); $('#data').value = data.join(', '); build();
      setStatus('Binary search needs sorted data, so the array was sorted first.');
    }
  }
  resetMarks();
  const m = measure(k, data, target);
  $('#time').textContent = m.time.toFixed(3) + ' ms';
  run = {gen: ALGOS[k](data, target), paused: false, busy: false, done: false};
  paint(); return true;
}
function finish() {
  run.done = true;
  if (INFO[$('#algo').value].type === 'sort') {
    data.forEach((_, i) => sortedSet.add(i)); mark.cmp = []; mark.swap = []; mark.pivot = -1;
    setStatus(`Sorted: ${cnt.c} comparisons, ${cnt.s} swaps/writes.`);
  }
  paint();
}
const delay = () => Math.max(0, Math.round(800 * Math.pow(1 - $('#spd').value / 101, 3)));
function ensureRun() {
  if (!run || run.done) { data = orig.slice(); build(); return prepare(); }
  return true;
}
async function play() {
  const me = run; me.busy = true; me.paused = false;
  while (run === me && !me.paused) {
    const r = me.gen.next();
    if (r.done) { finish(); break; }
    apply(r.value); await sleep(delay());
  }
  me.busy = false;
}
$('#start').onclick = () => { if (run && run.busy) return; if (ensureRun()) play(); };
$('#pause').onclick = () => { if (run) run.paused = true; };
$('#step').onclick = () => {
  if (run && run.busy) { run.paused = true; return; }
  if (!ensureRun()) return;
  const r = run.gen.next(); r.done ? finish() : apply(r.value);
};
$('#reset').onclick = () => { setData(orig); setStatus('Reset to the original data.'); };
$('#apply').onclick = () => {
  const arr = $('#data').value.split(/[\s,]+/).map(Number).filter(x => Number.isFinite(x) && x > 0).slice(0, 60);
  if (arr.length < 2) return setStatus('Enter at least 2 positive numbers separated by commas.');
  setData(arr); setStatus(`Loaded ${arr.length} numbers.`);
};
$('#rand').onclick = () => { setData(randomArray(+$('#size').value)); setStatus('New random array.'); };
$('#size').oninput = e => $('#sizeOut').textContent = e.target.value;

/* ---------- 5. Complexity table ---------- */
const tb = $('#cx tbody');
for (const [k, v] of Object.entries(INFO)) {
  const tr = document.createElement('tr'); tr.dataset.k = k;
  tr.innerHTML = `<td>${v.name}</td><td>${v.best}</td><td>${v.avg}</td><td>${v.worst}</td><td>${v.space}</td>`;
  tr.onclick = () => { $('#algo').value = k; selectAlgo(); };
  tb.append(tr);
}
function selectAlgo() {
  const k = $('#algo').value;
  tb.querySelectorAll('tr').forEach(r => r.classList.toggle('sel', r.dataset.k === k));
  $('#note').textContent = INFO[k].name + ': ' + INFO[k].note;
  $('#target').disabled = INFO[k].type !== 'search';
  run = null; resetMarks(); data = orig.slice(); build();
  setStatus(`${INFO[k].name} selected. Press Start.`);
}
$('#algo').onchange = selectAlgo;

/* ---------- 6. Benchmark chart (drawn on canvas) ---------- */
const COLORS = {bubble:'#e4572e', selection:'#f2a900', merge:'#1f9e89', quick:'#2f5bff'};
function bench() {
  const sizes = [50, 100, 200, 400, 800, 1500], met = $('#metric').value, res = {};
  $('#bench').textContent = 'Running...';
  setTimeout(() => {
    for (const k of Object.keys(COLORS)) res[k] = sizes.map(n => {
      const arr = Array.from({length:n}, () => Math.floor(Math.random() * 1e4));
      if (met === 'time') return Math.min(...[1, 2, 3].map(() => measure(k, arr).time));
      const m = measure(k, arr); return met === 'cmp' ? m.c : m.s;
    });
    drawChart(sizes, res, met); $('#bench').textContent = 'Run comparison';
  }, 30);
}
function drawChart(sizes, res, met) {
  const cv = $('#chart'), g = cv.getContext('2d'), W = cv.width, H = cv.height, P = {l:70, r:20, t:36, b:40};
  g.clearRect(0, 0, W, H); g.font = '13px Sora, sans-serif';
  const vals = Object.values(res).flat().map(v => Math.log10(Math.max(v, 1e-3)));
  const lo = Math.floor(Math.min(...vals)), hi = Math.ceil(Math.max(...vals)) || lo + 1;
  const X = i => P.l + i * (W - P.l - P.r) / (sizes.length - 1);
  const Y = v => H - P.b - (Math.log10(Math.max(v, 1e-3)) - lo) / (hi - lo) * (H - P.t - P.b);
  g.strokeStyle = '#cfdae8'; g.fillStyle = '#5b6b86'; g.textAlign = 'right';
  for (let p = lo; p <= hi; p++) {
    const y = Y(Math.pow(10, p)); g.beginPath(); g.moveTo(P.l, y); g.lineTo(W - P.r, y); g.stroke();
    g.fillText(p >= 3 ? (10 ** p / 1000) + 'k' : String(+(10 ** p).toPrecision(3)), P.l - 8, y + 4);
  }
  g.textAlign = 'center'; sizes.forEach((n, i) => g.fillText(n, X(i), H - 16));
  g.fillText('array size (items)', W / 2, H - 2);
  let lx = P.l;
  for (const [k, arr] of Object.entries(res)) {
    g.strokeStyle = g.fillStyle = COLORS[k]; g.lineWidth = 3; g.beginPath();
    arr.forEach((v, i) => i ? g.lineTo(X(i), Y(v)) : g.moveTo(X(i), Y(v))); g.stroke();
    arr.forEach((v, i) => { g.beginPath(); g.arc(X(i), Y(v), 4, 0, 7); g.fill(); });
    g.textAlign = 'left'; g.fillRect(lx, 12, 12, 12); g.fillStyle = '#14213d'; g.fillText(INFO[k].name, lx + 18, 23); lx += 150;
  }
  g.lineWidth = 1;
}
$('#bench').onclick = bench;

/* ---------- 7. Start ---------- */
setData(randomArray(20)); selectAlgo();

/* ---------- 11. Chart colours come from style.css ---------- */
const cssv = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
function drawChart(sizes, res, met) {
  const cv = $('#chart'), g = cv.getContext('2d'), W = cv.width, H = cv.height, P = {l:70, r:20, t:36, b:40};
  g.clearRect(0, 0, W, H); g.font = '13px Sora, sans-serif';
  const vals = Object.values(res).flat().map(v => Math.log10(Math.max(v, 1e-3)));
  const lo = Math.floor(Math.min(...vals)), hi = Math.max(Math.ceil(Math.max(...vals)), lo + 1);
  const X = i => P.l + i * (W - P.l - P.r) / (sizes.length - 1);
  const Y = v => H - P.b - (Math.log10(Math.max(v, 1e-3)) - lo) / (hi - lo) * (H - P.t - P.b);
  g.strokeStyle = cssv('--chart-grid'); g.fillStyle = cssv('--chart-text'); g.textAlign = 'right';
  for (let p = lo; p <= hi; p++) {
    const y = Y(Math.pow(10, p)); g.beginPath(); g.moveTo(P.l, y); g.lineTo(W - P.r, y); g.stroke();
    g.fillText(p >= 3 ? (10 ** p / 1000) + 'k' : String(+(10 ** p).toPrecision(3)), P.l - 8, y + 4);
  }
  g.textAlign = 'center'; sizes.forEach((n, i) => g.fillText(n, X(i), H - 16));
  g.fillText('array size (items)', W / 2, H - 2);
  let lx = P.l;
  for (const [k, arr] of Object.entries(res)) {
    g.strokeStyle = g.fillStyle = cssv('--l-' + k); g.lineWidth = 3; g.beginPath();
    arr.forEach((v, i) => i ? g.lineTo(X(i), Y(v)) : g.moveTo(X(i), Y(v))); g.stroke();
    arr.forEach((v, i) => { g.beginPath(); g.arc(X(i), Y(v), 4, 0, 7); g.fill(); });
    g.textAlign = 'left'; g.fillRect(lx, 12, 12, 12); g.fillStyle = cssv('--ink'); g.fillText(INFO[k].name, lx + 18, 23); lx += 150;
  }
  g.lineWidth = 1;
}

/* ---------- 12. Bug fix: merge and quick sort must not receive the search target ---------- */
ALGOS.merge = a => merge(a);
ALGOS.quick = a => quick(a);

/* ---------- 13. Pseudocode panel ---------- */
const CODE = {
  linear: {lines: ['for i = 0 to n-1', '  if a[i] == target', '    return i   (found)', 'return -1   (not found)'], map: {cmp:1, found:2, miss:3}},
  binary: {lines: ['lo = 0, hi = n-1', 'while lo <= hi', '  mid = (lo + hi) / 2', '  if a[mid] == target: return mid', '  else if a[mid] < target: lo = mid + 1', '  else: hi = mid - 1', 'return -1   (not found)'], map: {range:2, cmp:3, found:3, miss:6}},
  bubble: {lines: ['for end = n-1 down to 1', '  for j = 0 to end-1', '    if a[j] > a[j+1]', '      swap a[j], a[j+1]', '  if no swap in this pass: stop'], map: {cmp:2, swap:3, sorted:4}},
  selection: {lines: ['for i = 0 to n-2', '  min = i', '  for j = i+1 to n-1', '    if a[j] < a[min]: min = j', '  swap a[i], a[min]'], map: {cmp:3, swap:4, sorted:4}},
  merge: {lines: ['mergeSort(l, r)', '  sort the left half, sort the right half', '  merge the two sorted halves:', '    compare the front of each half', '    copy the smaller one into the array'], map: {cmp:3, set:4}},
  quick: {lines: ['quickSort(lo, hi)', '  pivot = a[hi]', '  for j = lo to hi-1', '    if a[j] < pivot: swap a[i], a[j]; i++', '  swap a[i], a[hi]   (pivot goes to its place)', '  quickSort(lo, i-1); quickSort(i+1, hi)'], map: {pivot:1, cmp:3, swap:3, sorted:5}}
};
const codeSec = document.createElement('section');
codeSec.className = 'panel';
codeSec.innerHTML = '<h2>Pseudocode: <span id="codeTitle"></span></h2><p class="note">The highlighted line is the step being animated right now.</p><div id="code" class="code"></div>';
$('.stats').after(codeSec);

let codeKey = '';
function showCode() {
  const k = $('#algo').value; if (k === codeKey) return;
  codeKey = k; $('#codeTitle').textContent = INFO[k].name; $('#code').innerHTML = '';
  CODE[k].lines.forEach(l => { const d = document.createElement('div'); d.className = 'ln'; d.textContent = l; $('#code').append(d); });
}
function lightLine(e) {
  const k = $('#algo').value; let n = -1;
  if (e) n = (k === 'quick' && e.t === 'swap' && e.j === mark.pivot) ? 4 : (CODE[k].map[e.t] ?? -1);
  [...$('#code').children].forEach((d, i) => d.classList.toggle('on', i === n));
}
/* wrap the existing functions so the panel follows the animation */
const _apply = apply, _finish = finish, _setData = setData, _selectAlgo = selectAlgo;
apply = e => { _apply(e); showCode(); lightLine(e); };
finish = () => { _finish(); lightLine(null); };
setData = arr => { _setData(arr); lightLine(null); };
selectAlgo = () => { _selectAlgo(); showCode(); lightLine(null); };
$('#algo').onchange = selectAlgo;
showCode();