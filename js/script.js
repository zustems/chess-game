/* ============================================================
   InsideOutBoxed Chess v0.1 — Game Engine & UI Logic
   ============================================================ */

const COLS = 12, ROWS = 8;
const FILES = 'abcdefghijkl';
const GLYPH = { K:'♚', Q:'♛', R:'♜', B:'♝', N:'♞', P:'♟' };
const FORGE_NEXT = { P:'N', N:'B', B:'R', R:'Q', Q:null };

let state = null;
let undoStack = [];

/* --- Utilities --- */
const inBounds = (c,r)=> c>=0 && c<COLS && r>=0 && r<ROWS;
const idx = (c,r)=> r*COLS + c;
const opp = c => c==='w' ? 'b' : 'w';
const randInt = n => Math.floor(Math.random()*n);
const isLastRank = (r,color)=> color==='w' ? r===ROWS-1 : r===0;

function cloneState(s){
  return JSON.parse(JSON.stringify(s));
}

/* --- State Creation --- */
function createInitialState(){
  const board = new Array(COLS*ROWS).fill(null);
  const back = ['R','N','B','Q','K','B','N','R'];
  const startCol = 2; // Centered

  for(let i=0;i<8;i++){
    board[idx(startCol+i,0)] = {type:back[i], color:'w'};
    board[idx(startCol+i,1)] = {type:'P', color:'w'};
    board[idx(startCol+i,7)] = {type:back[i], color:'b'};
    board[idx(startCol+i,6)] = {type:'P', color:'b'};
  }

  const nodes = [];
  const nodeTypes = ['gold','intel','forge'];
  const midSquares = [];
  for(let c of [5,6]) for(let r=0;r<ROWS;r++) midSquares.push(idx(c,r));
  
  const picks = midSquares.sort(()=>Math.random()-0.5).slice(0,3);
  picks.forEach((sq,i)=> nodes.push({sq, type:nodeTypes[i], color:null}));

  return {
    board,
    nodes,
    turn:'w',
    resources: { w:{gold:0,intel:0,forge:0,captives:0},
                 b:{gold:0,intel:0,forge:0,captives:0} },
    lastMove: null,
    phase:'idle', // idle | intel-select-dest | gold-select | forge-select | spawn-select
    selected: null,
    pendingIntel: null,
    gameOver: false,
    winner: null,
    log: []
  };
}

/* --- Board Helpers --- */
function pieceAt(s,c,r){ if(!inBounds(c,r)) return null; return s.board[idx(c,r)]; }
function nodeAt(s,c,r){ return s.nodes.find(n=>n.sq===idx(c,r)) || null; }

/* --- Move Generation --- */
function genPseudoMoves(s, c, r, ignoreCheck=false){
  const p = pieceAt(s,c,r);
  if(!p) return [];
  const moves = [];
  const add = (tc,tr,{captureOnly=false, quietOnly=false}={})=>{
    if(!inBounds(tc,tr)) return false;
    const t = pieceAt(s,tc,tr);
    if(t && t.color===p.color) return false;
    if(captureOnly && !t) return false;
    if(quietOnly && t) return false;
    moves.push({from:[c,r],to:[tc,tr],capture:!!t});
    return !t;
  };

  if(p.type==='P'){
    const dir = p.color==='w' ? 1 : -1;
    const startRank = p.color==='w' ? 1 : 6;
    if(inBounds(c,r+dir) && !pieceAt(s,c,r+dir)){
      add(c,r+dir);
      if(r===startRank && !pieceAt(s,c,r+2*dir)) add(c,r+2*dir);
    }
    for(const dc of [-1,1]){
      const tc=c+dc, tr=r+dir;
      if(!inBounds(tc,tr)) continue;
      const t = pieceAt(s,tc,tr);
      if(t && t.color!==p.color) moves.push({from:[c,r],to:[tc,tr],capture:true});
      if(s.lastMove && s.lastMove.piece==='P' && s.lastMove.to[0]===tc && s.lastMove.to[1]===r
         && s.lastMove.from[1]===r+2*dir && s.lastMove.color!==p.color && !t){
        moves.push({from:[c,r],to:[tc,tr],capture:true, enPassant:true});
      }
    }
  }
  else if(p.type==='N'){
    for(const [dc,dr] of [[1,2],[2,1],[-1,2],[-2,1],[1,-2],[2,-1],[-1,-2],[-2,-1]]) add(c+dc,r+dr);
  }
  else if(p.type==='B'){
    for(const [dc,dr] of [[1,1],[1,-1],[-1,1],[-1,-1]]){
      let tc=c+dc,tr=r+dr;
      while(inBounds(tc,tr)){
        const cont = add(tc,tr);
        if(!cont) break;
        tc+=dc; tr+=dr;
      }
    }
  }
  else if(p.type==='R'){
    for(const [dc,dr] of [[1,0],[-1,0],[0,1],[0,-1]]){
      let tc=c+dc,tr=r+dr;
      while(inBounds(tc,tr)){
        const cont = add(tc,tr);
        if(!cont) break;
        tc+=dc; tr+=dr;
      }
    }
  }
  else if(p.type==='Q'){
    for(const [dc,dr] of [[1,1],[1,-1],[-1,1],[-1,-1],[1,0],[-1,0],[0,1],[0,-1]]){
      let tc=c+dc,tr=r+dr;
      while(inBounds(tc,tr)){
        const cont = add(tc,tr);
        if(!cont) break;
        tc+=dc; tr+=dr;
      }
    }
  }
  else if(p.type==='K'){
    for(const [dc,dr] of [[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]]) add(c+dc,r+dr);
  }

  if(ignoreCheck) return moves;
  const legal = [];
  for(const m of moves){
    if(!moveLeavesKingInCheck(s, m, p.color)) legal.push(m);
  }
  return legal;
}

function findKing(s,color){
  for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
    const p = pieceAt(s,c,r);
    if(p && p.type==='K' && p.color===color) return [c,r];
  }
  return null;
}

function isSquareAttacked(s, c, r, byColor){
  for(let rr=0;rr<ROWS;rr++) for(let cc=0;cc<COLS;cc++){
    const p = pieceAt(s,cc,rr);
    if(!p || p.color!==byColor) continue;
    const ms = genPseudoMoves(s, cc, rr, true);
    for(const m of ms){
      if(m.to[0]===c && m.to[1]===r) return true;
    }
  }
  return false;
}

function kingInCheck(s,color){
  const k = findKing(s,color);
  if(!k) return false;
  return isSquareAttacked(s, k[0], k[1], opp(color));
}

function moveLeavesKingInCheck(s, move, color){
  const test = cloneState(s);
  const [fc,fr] = move.from, [tc,tr] = move.to;
  const moving = test.board[idx(fc,fr)];
  test.board[idx(tc,tr)] = moving;
  test.board[idx(fc,fr)] = null;
  if(move.enPassant){
    const epRank = moving.color==='w' ? tr-1 : tr+1;
    test.board[idx(tc,epRank)] = null;
  }
  return kingInCheck(test, color);
}

function isCheckmate(s,color){
  if(!kingInCheck(s,color)) return false;
  for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
    const p = pieceAt(s,c,r);
    if(p && p.color===color && genPseudoMoves(s,c,r).length>0) return false;
  }
  return true;
}

/* --- Core Mechanics --- */
function applyMove(s, move){
  undoStack.push(cloneState(s));
  const [fc,fr] = move.from, [tc,tr] = move.to;
  const piece = s.board[idx(fc,fr)];
  let captured = s.board[idx(tc,tr)];

  if(move.enPassant){
    const epRank = piece.color==='w' ? tr-1 : tr+1;
    captured = s.board[idx(tc,epRank)];
    s.board[idx(tc,epRank)] = null;
    log(s, `${piece.color==='w'?'White':'Black'} captures en passant`, 'hl');
  }

  s.board[idx(tc,tr)] = piece;
  s.board[idx(fc,fr)] = null;

  if(captured){
    s.resources[piece.color].captives += 1;
    log(s, `${piece.color==='w'?'White':'Black'} captures ${captured.type}`, 'hl');
  }

  s.lastMove = {from:[fc,fr], to:[tc,tr], piece:piece.type, color:piece.color};

  if(piece.type==='P' && isLastRank(tr, piece.color)){
    piece.type = 'Q';
    log(s, `Pawn promotes to Queen on ${FILES[tc]}${tr+1}`, 'hl');
  }

  const n = nodeAt(s, tc, tr);
  if(n){
    s.resources[piece.color][n.type] += 1;
    s.resources[piece.color][n.type] = Math.min(3, s.resources[piece.color][n.type]);
    log(s, `${piece.color==='w'?'White':'Black'} collects ${n.type.toUpperCase()}`, 'hl');
    respawnNode(s, n);
  }

  s.phase = 'idle';
  s.selected = null;
  s.pendingIntel = null;
  s.turn = opp(s.turn);

  checkGameEnd(s);
  render();
}

function respawnNode(s, oldNode){
  const occupied = new Set(s.nodes.map(n=>n.sq));
  const candidates = [];
  for(let c of [5,6]) for(let r=0;r<ROWS;r++){
    const sq = idx(c,r);
    if(occupied.has(sq)) continue;
    if(s.board[sq]) continue;
    candidates.push(sq);
  }
  if(candidates.length===0) candidates.push(oldNode.sq);
  oldNode.sq = candidates[randInt(candidates.length)];
  oldNode.type = ['gold','intel','forge'][randInt(3)];
}

function checkGameEnd(s){
  for(const color of ['w','b']){
    const king = findKing(s,color);
    if(!king){
      s.gameOver = true;
      s.winner = opp(color);
      log(s, `${color==='w'?'White':'Black'} has no King — ${opp(color)==='w'?'White':'Black'} wins!`, 'hl');
      return;
    }
    if(isCheckmate(s,color)){
      s.gameOver = true;
      s.winner = opp(color);
      log(s, `Checkmate! ${opp(color)==='w'?'White':'Black'} wins!`, 'hl');
      return;
    }
  }
}

function log(s, text, cls){
  s.log.unshift({text, cls});
  if(s.log.length>40) s.log.pop();
}

/* --- Rendering --- */
const boardEl = document.getElementById('board');

function render(){
  if(!state) return;
  const s = state;
  boardEl.innerHTML = '';

  // Generate highlights
  let legalTargets = new Map();
  if(s.selected && s.phase==='idle'){
    const [sc,sr] = s.selected;
    const p = pieceAt(s,sc,sr);
    if(p && p.color===s.turn){
      for(const m of genPseudoMoves(s,sc,sr)) legalTargets.set(m.to[0]+','+m.to[1], m);
    }
  }

  let intelTargets = new Map();
  if(s.phase==='intel-select-dest' && s.pendingIntel){
    const [sc,sr] = s.pendingIntel;
    const p = pieceAt(s,sc,sr);
    if(p){
      for(const [dc,dr] of [[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]]){
        const tc=sc+dc, tr=sr+dr;
        if(!inBounds(tc,tr)) continue;
        const t = pieceAt(s,tc,tr);
        if(t && t.color===p.color) continue;
        const test = cloneState(s);
        test.board[idx(tc,tr)] = p; test.board[idx(sc,sr)] = null;
        if(kingInCheck(test, p.color)) continue;
        intelTargets.set(tc+','+tr, {from:[sc,sr], to:[tc,tr]});
      }
    }
  }

  let specialTargets = new Set();
  if(s.phase==='gold-select'){
    for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
      const p = pieceAt(s,c,r); if(p && p.color===s.turn && p.type==='P') specialTargets.add(c+','+r);
    }
  }
  if(s.phase==='forge-select'){
    for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
      const p = pieceAt(s,c,r); if(p && p.color===s.turn && p.type!=='K' && FORGE_NEXT[p.type]) specialTargets.add(c+','+r);
    }
  }
  if(s.phase==='spawn-select'){
    for(let c=0;c<COLS;c++) for(let r of (s.turn==='w'?[0,1]:[6,7])){
      if(!pieceAt(s,c,r)) specialTargets.add(c+','+r);
    }
  }

  // Draw board
  for(let r=ROWS-1; r>=0; r--){
    for(let c=0;c<COLS;c++){
      const sq = document.createElement('div');
      const isBox = (c===5 || c===6);
      sq.className = `sq ${isBox ? (r%2===0?'box':'box alt') : ((c+r)%2===0?'light':'dark')}`;
      
      const key = c+','+r;
      
      // Last move highlight
      if(s.lastMove && ((s.lastMove.from[0]===c && s.lastMove.from[1]===r) || (s.lastMove.to[0]===c && s.lastMove.to[1]===r))) {
        sq.classList.add('last');
      }
      
      // Selection highlight
      if(s.selected && s.selected[0]===c && s.selected[1]===r) {
        sq.classList.add('sel');
      }
      
      // Move targets
      if(legalTargets.has(key)){
        sq.classList.add('movable');
        if(legalTargets.get(key).capture) sq.classList.add('capture');
      }
      if(intelTargets.has(key)) sq.classList.add('movable');
      
      // Special ability targets
      if(specialTargets.has(key)){
        sq.style.boxShadow = 'inset 0 0 0 3px var(--accent)';
      }

      // Check highlight
      const kp = findKing(s, s.turn);
      if(kp && kp[0]===c && kp[1]===r && kingInCheck(s,s.turn)) sq.classList.add('check');

      // Coordinates
      if(r===0){
        const f = document.createElement('div');
        f.className = 'coord file'; f.textContent = FILES[c];
        sq.appendChild(f);
      }
      if(c===0){
        const rk = document.createElement('div');
        rk.className = 'coord rank'; rk.textContent = r+1;
        sq.appendChild(rk);
      }

      // Piece
      const p = pieceAt(s,c,r);
      if(p){
        const el = document.createElement('div');
        el.className = `piece ${p.color}`;
        el.textContent = GLYPH[p.type];
        sq.appendChild(el);
      }

      // Node
      const n = nodeAt(s,c,r);
      if(n && !p){
        const el = document.createElement('div');
        el.className = `node ${n.type}`;
        sq.appendChild(el);
      }

      sq.onclick = () => handleSquareClick(c,r);
      boardEl.appendChild(sq);
    }
  }

  updateUI();
}

function handleSquareClick(c,r){
  const s = state;
  if(s.gameOver) return;

  // 1. Intel destination selection
  if(s.phase==='intel-select-dest' && s.pendingIntel){
    const sc=s.pendingIntel[0], sr=s.pendingIntel[1];
    const test = cloneState(s);
    const p = test.board[idx(sc,sr)];
    const t = test.board[idx(c,r)];
    if((Math.abs(c-sc)<=1 && Math.abs(r-sr)<=1 && (c!==sc||r!==sr)) && (!t || t.color!==p.color)){
      test.board[idx(c,r)] = p; test.board[idx(sc,sr)] = null;
      if(!kingInCheck(test, p.color)){
        undoStack.push(cloneState(s));
        s.board[idx(c,r)] = s.board[idx(sc,sr)];
        s.board[idx(sc,sr)] = null;
        if(t) s.resources[p.color].captives += 1;
        const n = nodeAt(s,c,r);
        if(n){ s.resources[p.color][n.type] = Math.min(3, s.resources[p.color][n.type]+1); respawnNode(s,n); }
        s.resources[p.color].intel -= 1;
        log(s, `Intel step played`, 'hl');
        s.phase='idle'; s.pendingIntel=null; s.selected=null;
        s.turn = opp(s.turn);
        checkGameEnd(s);
        render();
      }
    }
    return;
  }

  // 2. Gold selection
  if(s.phase==='gold-select'){
    const p = pieceAt(s,c,r);
    if(p && p.color===s.turn && p.type==='P'){
      undoStack.push(cloneState(s));
      p.type='Q';
      s.resources[p.color].gold -= 1;
      log(s, `Gold: Pawn promoted to Queen`, 'hl');
      s.phase='idle'; s.turn=opp(s.turn); checkGameEnd(s); render();
    }
    return;
  }

  // 3. Forge selection
  if(s.phase==='forge-select'){
    const p = pieceAt(s,c,r);
    if(p && p.color===s.turn && p.type!=='K' && FORGE_NEXT[p.type]){
      undoStack.push(cloneState(s));
      const oldT = p.type;
      p.type = FORGE_NEXT[p.type];
      s.resources[p.color].forge -= 1;
      log(s, `Forge: ${oldT} upgraded to ${p.type}`, 'hl');
      s.phase='idle'; s.turn=opp(s.turn); checkGameEnd(s); render();
    }
    return;
  }

  // 4. Spawn selection
  if(s.phase==='spawn-select'){
    const isOwnBack = s.turn==='w' ? (r===0||r===1) : (r===6||r===7);
    if(isOwnBack && !pieceAt(s,c,r)){
      undoStack.push(cloneState(s));
      s.board[idx(c,r)] = {type:'P', color:s.turn};
      s.resources[s.turn].captives -= 2;
      log(s, `Spawned a Pawn on ${FILES[c]}${r+1}`, 'hl');
      s.phase='idle'; s.turn=opp(s.turn); checkGameEnd(s); render();
    }
    return;
  }

  // 5. Standard movement
  if(s.selected){
    const [sc,sr] = s.selected;
    const moves = genPseudoMoves(s,sc,sr);
    const m = moves.find(m => m.to[0]===c && m.to[1]===r);
    if(m){
      applyMove(s, m);
      return;
    }
  }

  // 6. Select a new piece
  const p = pieceAt(s,c,r);
  if(p && p.color===s.turn){
    s.selected = [c,r];
  } else {
    s.selected = null;
  }
  render();
}

/* --- UI Syncing --- */
function updateUI(){
  const s = state;
  
  // Turn indicator
  document.getElementById('turnDot').className = `dot ${s.turn==='w'?'':'black'}`;
  document.getElementById('turnLabel').textContent = s.gameOver 
    ? (s.winner === 'w' ? 'White Wins!' : 'Black Wins!')
    : (s.turn==='w' ? 'White to move' : 'Black to move');

  // Mode pill
  const pill = document.getElementById('modePill');
  if(s.phase==='idle'){
    pill.textContent = s.gameOver ? 'Game Over' : (s.selected ? 'Piece selected' : 'Select a piece');
    pill.className = 'mode-pill';
  } else {
    pill.textContent = `Action: ${s.phase.split('-')[0].toUpperCase()}`;
    pill.className = 'mode-pill on';
  }

  // Resources
  const r = s.resources.w;
  document.getElementById('rGold').textContent = r.gold;
  document.getElementById('rIntel').textContent = r.intel;
  document.getElementById('rForge').textContent = r.forge;
  document.getElementById('rCaptive').textContent = r.captives;

  const e = s.resources.b;
  document.getElementById('eGold').textContent = e.gold;
  document.getElementById('eIntel').textContent = e.intel;
  document.getElementById('eForge').textContent = e.forge;
  document.getElementById('eCaptive').textContent = e.captives;

  // Action Buttons
  const isMyTurn = s.turn === 'w' && !s.gameOver;
  
  document.getElementById('btnGold').disabled = !(isMyTurn && r.gold > 0 && s.phase==='idle' && hasPawn('w'));
  document.getElementById('btnIntel').disabled = !(isMyTurn && r.intel > 0 && s.phase==='idle');
  document.getElementById('btnForge').disabled = !(isMyTurn && r.forge > 0 && s.phase==='idle' && hasUpgradablePiece('w'));
  document.getElementById('btnSpawn').disabled = !(isMyTurn && r.captives >= 2 && s.phase==='idle' && hasEmptyBackRank('w'));

  document.getElementById('btnCancel').style.display = s.phase !== 'idle' ? 'block' : 'none';

  // Log
  const logEl = document.getElementById('log');
  logEl.innerHTML = s.log.map(l => `<div class="${l.cls||''}">${l.text}</div>`).join('');
}

function hasPawn(color){
  for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
    const p = pieceAt(state,c,r); if(p && p.color===color && p.type==='P') return true;
  }
  return false;
}
function hasUpgradablePiece(color){
  for(let r=0;r<ROWS;r++) for(let c=0;c<COLS;c++){
    const p = pieceAt(state,c,r); 
    if(p && p.color===color && p.type!=='K' && FORGE_NEXT[p.type]) return true;
  }
  return false;
}
function hasEmptyBackRank(color){
  const rows = color==='w' ? [0,1] : [6,7];
  for(let r of rows) for(let c=0;c<COLS;c++){
    if(!pieceAt(state,c,r)) return true;
  }
  return false;
}

/* --- Button Event Listeners --- */
document.getElementById('btnGold').onclick = () => {
  state.phase = 'gold-select'; state.selected = null; render();
};
document.getElementById('btnIntel').onclick = () => {
  state.phase = 'intel-select-source'; state.selected = null; render();
};
document.getElementById('btnForge').onclick = () => {
  state.phase = 'forge-select'; state.selected = null; render();
};
document.getElementById('btnSpawn').onclick = () => {
  state.phase = 'spawn-select'; state.selected = null; render();
};
document.getElementById('btnCancel').onclick = () => {
  state.phase = 'idle'; state.selected = null; state.pendingIntel = null; render();
};

// Intel requires a two-step click (source then destination)
// Intercept for intel-select-source
const originalHandleSquareClick = handleSquareClick;
handleSquareClick = function(c,r) {
  const s = state;
  if(s.phase==='intel-select-source'){
    const p = pieceAt(s,c,r);
    if(p && p.color===s.turn){
      s.pendingIntel = [c,r];
      s.phase = 'intel-select-dest';
      render();
      return;
    }
  }
  originalHandleSquareClick(c,r);
};

/* --- Controls --- */
document.getElementById('btnNew').onclick = () => {
  state = createInitialState();
  undoStack = [];
  log(state, "New game started.");
  render();
};

document.getElementById('btnUndo').onclick = () => {
  if(undoStack.length > 0){
    state = undoStack.pop();
    render();
  }
};

/* --- Init --- */
state = createInitialState();
log(state, "Game started. White to move.");
render();