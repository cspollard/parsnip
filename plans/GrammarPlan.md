# Generic formal grammar support: plan

Roadmap for adding generic formal grammar lexing, parsing, and proved round-tripping
to `parsnip`, keeping the repository's existing invariants: `--safe --cubical-compatible`,
no postulates, depending only on `standard-library`, and proved right inverses
(`parse (print x) ≈ x` as stdlib `RightInverse` stages).

## Goals

1. **Start simple:** build the smallest generic grammar layer that can express and
   round-trip real formats before tackling heavier generator classes.
2. **Prove unambiguity for potentially ambiguous sources:** any grammar notation that
   can express ambiguous grammars (ABNF, EBNF, CFGs, `.y` files) must come with an
   explicit proof (or decidable checker) that the accepted grammar is unambiguous—or
   restrict derivation trees to a canonical `Valid` subset where `print` is injective.
3. **Reuse existing infrastructure:** align with `Data.Stage` (`RightInverse` +
   setoid equality), `Data.Lexer` (`TokenLang`), `Data.Char.Class`,
   `Data.Char.Fast`, `Data.Escape`, and `Data.Container.Spec`.

## What exists vs. what is missing

| Piece | Status |
|---|---|
| `Data.Stage` (`RightInverse`, `Subtype`, `mkStage`) | Done |
| `Data.Lexer` (`TokenLang`, fuel-bounded `tokenize`, `lexer` stage) | Done |
| `Data.Lexer.Span`, `Data.Lexer.Whitespace`, `Data.Escape`, `Data.Char.Class`, `Data.Char.Fast` | Done |
| `Data.Container.Spec` (indexed-container AST conformance scaffolding) | Done (untracked) |
| `Data.Invertible.{Core,Combinators,Char}` (`unitP`, `_⨂_`, `mapIso`, `litChar`, `litString`) | Minimal; `List Char` / `LeftInverse` / `_≡_` only |
| Generic grammar AST (alternation, repetition, named nonterminal recursion) | Missing |
| Generic parser/printer interpreter + round-trip theorem | Missing |
| Formal `Unambiguous` predicate and checkers (LL(1), non-interference, LR validator) | Missing |
| External grammar front-end (ABNF / EBNF / etc.) | Missing |

## Candidate syntaxes & grammar classes (simplest first)

| Target | Role | Unambiguous by construction? | Round-trip strategy | Ambiguity-proof approach |
|---|---|---|---|---|
| **Internal typed grammar EDSL** | Core IR (token- or char-level) | Only with side conditions | Generic CST `parse (print t) ≡ just t` (plus optional `Stage` to AST) | Carry explicit witnesses (disjoint lookahead / LL(1) / `Valid` tree predicate) |
| **ABNF (RFC 5234 + RFC 7405 `%s`)** | First external syntax (scannerless, small, self-describing) | No | CST round-trip over validated subset; domain AST via `Data.Stage` | Check LL(1) / disjoint alternatives (or reject ambiguous rules); handle case-insensitivity explicitly |
| **Regex / Alex-style rules** | Declarative lexer generation over `Data.Lexer` | Per-token: yes | Reuse `Data.Lexer.Lexing` (`ValidTokens → Chars`) | Prove maximal-munch non-interference (`NotAdjacent` / `okFollow` generalized across rule sets) |
| **W3C EBNF** (`::=`, `*`, `+`, `?`, `\|`) | Spec interop (XML/CSS/HTML style) | No | Translate to internal grammar IR → CST | Same LL(1) / unambiguity checker as ABNF |
| **ISO/IEC 14977 EBNF** | Broader spec interop | No | Translate to internal grammar IR → CST | Same LL(1) / unambiguity checker as ABNF |
| **PEG** (ordered choice `e₁ / e₂`) | Deterministic scannerless/token parsing | Deterministic, not CFG-unambiguous | Round-trip canonical derivations only | Prove branch-shadowing freedom (no `e₂` output matches a prefix accepted by `e₁`) |
| **Yacc / Bison / Happy (`.y`)** | Full LR(1) / LALR(1) expressiveness | Conflict-free: yes; with precedence/assoc: no | Unverified external table generator + verified Agda validator + shift-reduce engine | Validated conflict-free table proves unambiguity; resolved conflicts require canonical `ValidTree` |
| **BiYacc / Invertible actions** | Direct AST-level round-tripping | Yes (by design) | Restrict semantic actions to isomorphisms/lenses (`A ↔ rhs`) | Inherited from grammar check + bijectivity of actions |

## Phased plan

### Phase 1 — Core generic grammar IR and interpreter
- Define a small typed grammar universe (`Data.Grammar.Core`), parameterized by a
  terminal type (so it works for both `List Char` and `List Token`):
  - terminals / predicates (reusing `Data.Char.Class` / decidable equality),
  - epsilon / unit,
  - sequence,
  - alternation,
  - bounded & unbounded repetition (`n*m`, `*`, `+`, `?`),
  - named nonterminal references (recursive grammar environment).
- Define concrete syntax trees (CSTs) indexed by grammar expression / nonterminal,
  with `yield : CST → List Tok`.
- Write a fuel-bounded recursive-descent interpreter mirroring `Data.JSON.Parser`,
  and unify or bridge with `Data.Invertible.Core` (aligning on `Data.Stage`'s
  `RightInverse` + setoid contract).

### Phase 2 — Unambiguity definitions and checkers
- State unambiguity explicitly: for a grammar `G` and start symbol `S`,
  ```text
  Unambiguous G S : ∀ {t₁ t₂ : CST G S} → yield t₁ ≡ yield t₂ → t₁ ≡ t₂
  ```
  (and the weaker `Valid`-indexed form when a format restricts canonical trees, e.g.,
  precedence/associativity or `ValidTokenSeq`).
- Implement a **decidable LL(1) checker** first:
  - nullability, `FIRST`, and `FOLLOW` sets (by least fixpoint / bounded iteration with
    a soundness proof),
  - disjoint `FIRST`/`FOLLOW` checks for every alternation and repetition boundary,
  - no left recursion (ensuring fuel termination on valid trees).
- Prove the headline lemma: **LL(1) implies both `Unambiguous` and round-trip
  `parse (yield t) ≡ just t`** (and lift to `Data.Stage.RightInverse`).

### Phase 3 — ABNF front-end (RFC 5234)
- Implement `Data.ABNF.*` as a small format in the existing `parsnip` style
  (AST, parser, printer, round-trip stage).
  - Support core RFC 5234 constructs: rules, `/`, concatenation, `n*m`, `[...]`,
    `(...)`, numeric ranges (`%x`/`%d`/`%b`), quoted strings.
  - Explicitly model case-insensitivity by default (RFC 5234) and optional
    case-sensitive strings (RFC 7405 `%s"..."`).
- Translate ABNF AST → `Data.Grammar.Core`, then run Phase 2's checker so any
  accepted ABNF grammar carries a machine-checked unambiguity and round-trip proof.
- Dogfooding target: parse RFC 5234's own grammar (or a JSON RFC 8259 subset) as a
  test case.

### Phase 4 — Declarative regex / lexer layer (optional, parallelizable)
- Add a small regex datatype compiled via **Brzozowski derivatives** (clean under
  `--safe --cubical-compatible`) producing a `Data.Lexer.TokenLang` instance.
- Support optional **start codes / lexer states** (indexing `TokenLang`) for
  stateful formats like XML/HTML/CSS.
- Add a non-interference check to help discharge `ValidTokenSeq` / `lex-print`.

### Phase 5 — Additional syntaxes & stronger classes (optional)
1. **W3C EBNF / ISO EBNF front-ends** translating into the same `Data.Grammar.Core` IR.
2. **PEG mode** with explicit shadowing-freedom proofs for round-tripping.
3. **LR(1) / LALR(1) engine + table validator** (CompCert/Menhir pattern):
   - Generate tables *externally* (no need to verify the generator inside Agda).
   - Write a decidable Agda **table validator** checking shift/reduce/goto invariants
     and conflict freedom.
   - Prove the small shift-reduce engine satisfies `Unambiguous` and
     `parse (yield t) ≡ just t` (and handle conflict resolution via `ValidTree`).
4. **Invertible semantic actions** (`A ↔ rhs`) and/or `Data.Container.Spec`
   integration to bridge from CSTs to typed domain ASTs.

## Explicit non-goals

- Verifying a full LR(1)/LALR(1) *table generator* inside Agda (use external
  generation + verified validation instead).
- Unconditional round-tripping of arbitrary ambiguous CFGs without disambiguation or
  a `ValidTree` canonical subset.
- Replacing the existing hand-written JSON/XML/CSS/HTML parsers unless the generic
  layer matches their performance and proof ergonomics.
