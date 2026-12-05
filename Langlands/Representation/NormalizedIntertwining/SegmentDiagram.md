# The diagram of normalized intertwining operators on segments of generic unitary blocks

## Notation

For `k : Fin m → ℕ` the segments `i = 1, …, m` have lengths `p_i = k_i + 1`, and
`b_i = k_i / 2` is a half-integer.

- `segmentPosition k` lists the positions `(i, c)`, `c = 0, …, k_i`, of the segments
  consecutively in the order of `i` (Mathlib's `finSigmaFinEquiv`); there are
  `r = Σ_i (k_i + 1)` positions.
- `segmentShape n k` is the block shape with block `n_i + 1` at every position of segment
  `i`, and `segmentBlocks k π` places `π_i`, a representation of `GL_{n_i + 1}(F)`, at
  those positions. This is MW's `π = π_1 ⊗ ⋯ ⊗ π_1 ⊗ ⋯ ⊗ π_m ⊗ ⋯ ⊗ π_m`, `π_i` repeated
  `p_i` times.
- `segmentBlockShape n k` is the block shape `((k_1 + 1)(n_1 + 1), …, (k_m + 1)(n_m + 1))`
  with `m` blocks. Its block `i` occupies the rows of segment `i` of `segmentShape n k`. It
  is the shape of MW's `J = J_1 ⊗ ⋯ ⊗ J_m`.
- `segmentParameter k t`, for `t ∈ ℂ^m`, is MW's `λ(t)`: at position `(i, c)` it is
  `b_i - c + t_i`, so segment `i` carries `(b_i + t_i, b_i - 1 + t_i, …, -b_i + t_i)`.
- `segmentReversal k` is MW's `w`, the permutation reversing the order inside each
  segment.

## Statement

`GenericSegmentDiagramStatement` says the following.

**Data and hypotheses.**

- `π_1, …, π_m` are generic (`Whittaker.IsGeneric`) unitarizable representations of
  `GL_{n_i + 1}(F)`, and `ε ≤ 1`.
- Every `π_i` is isomorphic to `F.canonicalTopologicalData.twistedProductInduced C δ v`
  with `δ_l` irreducible, unitarizable and square-integrable, `|v_l| < 1/2` and
  `ε ≤ 1 - 2|v_l|`. So `ε` is at most MW's `e(J_i) = inf_l (1 - 2|v_l|)` (§I.10), and
  hence at most `e(J) = inf_i e(J_i)`.
- `J_1, …, J_m` are smooth representations of the groups `GL_{(k_i + 1)(n_i + 1)}(F)`
  (a family of blocks on `segmentBlockShape n k`). Each `J_i` is isomorphic to the image
  of a value `A` of `N(w_i, π_i ⊗ ⋯ ⊗ π_i, (b_i, b_i - 1, …, -b_i))`. Here the block shape
  is `BlockShape.uniform (k_i + 1) (n_i + 1)` and `w_i = Fin.revPerm`. This makes `J_i`
  MW's `J(π_i, -b_i, b_i)`, the image of `N(w_i, π_i[b_i] ⊗ ⋯ ⊗ π_i[-b_i], 0)`, with the
  twists carried by the parameter.
- `I(J, t)`, for `t ∈ ℂ^m`, is `induced (segmentBlockShape n k) J t`, the normalized
  induction of `J_1[t_1] ⊗ ⋯ ⊗ J_m[t_m]`.

Let `σ, w' ∈ S_r` and `s ∈ ℂ^m`. Write `S = segmentShape n k` and put

- `π' = w'⁻¹ π` (on the shape `w'⁻¹ S`) and `λ'(t) = w'⁻¹ λ(t)`, as in MW;
- `ρ = w' π'` and `λ(t) = w' λ'(t)`, which are MW's `π` and `λ(t)` written so that the
  operators below compose;
- `wρ` and `wλ(t)`.

Let `H₁, …, H₆` be the restrictions of six normalized families:

| family | normalized operator | restricted along |
| --- | --- | --- |
| `H₁` | `N(w', π', ·)` | `t ↦ λ'(t)` |
| `H₂` | `N(w, ρ, ·)` | `t ↦ λ(t)` |
| `H₃` | `N(ww', π', ·)` | `t ↦ λ'(t)` |
| `H₄` | `N(σw, ρ, ·)` | `t ↦ λ(t)` |
| `H₅` | `N(σww', π', ·)` | `t ↦ λ'(t)` |
| `H₆` | `N(σ, wρ, ·)` | `t ↦ wλ(t)` |

Write `A₁, …, A₅` for values of `H₁, …, H₅`. Assume MW's conditions:

- (a) `Re(λ'(s)_{j₁} - λ'(s)_{j₂}) > -ε` for all `j₁ < j₂`;
- (b) `σ` is increasing on each segment;
- (c) `Re(s_i - s_j) > -ε` for all `i < j`.

**The realization of `I(J, t)`.** There is a family of intertwining maps
`E(t) : I(J, t) → I(wρ, wλ(t))`, `t ∈ ℂ^m`, with the following three properties:

- one linear map `e` of compact charts satisfies `E(t)f|_K = e(f|_K)` for all `t` and `f`,
  where `K = GL_N(O_F)`;
- every `E(t)` is injective;
- at every `t` where `H₂` has a value `A₂`, the image of `E(t)` is the image of `A₂`, as
  subrepresentations of `I(wρ, wλ(t))`.

**The family `N_σ`.** A presentation `Q` of a family `I(J, t) → I(σwρ, σwλ(t))` (a
`RationalFamily` along the parameter maps `t ↦ t` and `t ↦ σwλ(t)`) presents `N_σ` when
it satisfies the following. There is a presentation `P₆` of `H₆`, with denominator `den₆`,
such that `den₆(t) · (Q.num t f)(g) = Q.den(t) · (P₆.num t (E(t) f))(g)` for all `t`, `f` and
`g ∈ GL_N(F)`. So `N_σ(t) = N(σ, wρ, wλ(t)) ∘ E(t)` as rational families. Holomorphy and
values of `N_σ` are `IsHolomorphicAt` and `IsValueAt` for this property of presentations.

**Conclusions.** The realization `E` can be chosen so that:

- (i) at every `t ∈ ℂ^m` where `H₁, …, H₅` and `N_σ` are holomorphic, all their values
  `A₁, …, A₅` and `N_σ(t)` at `t` satisfy:
  - `A₃ = A₂ ∘ A₁`;
  - `A₅ = A₄ ∘ A₁`;
  - `N_σ(t) h = A₄ f` whenever `E(t) h = A₂ f`, that is, `N_σ(t) ∘ E(t)⁻¹ ∘ A₂ = A₄`;
- (ii) `H₁, …, H₅` and `N_σ` are holomorphic at `s`. For all values `A₃` of `H₃` and
  `N_σ(s)` of `N_σ` at `s`:
  - the image of `A₃` is `E(s)(I(J, s))`. Every `A₃ f` is some `E(s) h`, and every
    `E(s) h` is some `A₃ f`;
  - `N_σ(s) ≠ 0`.

The identities in (i) and (ii), and the defining identity of `N_σ`, compare functions in
induced representations whose shapes and blocks are equal by definition but written
differently. They are stated as identities of the functions on `GL_N(F)` (`inducedEval`).

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`N(σ, π, s)`, their presentations (`RationalFamily`), restrictions along parameter maps
(`IsRestrictedPresentation`), holomorphy and values are those of the modules
`Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.11, Proposition, printed pp. 640–641, in the notation of §I.8, printed
  pp. 633–634.
  - The diagram of (i) has the top arrow `N(w', π', λ'(t))` from `I(π', λ'(t))` to
    `I(π, λ(t))`, the arrows `N(ww', π', λ'(t))` and `N(w, π, λ(t))` to `I(J, t)`, and the
    arrow `N_σ(t)` from `I(J, t)` to `I(σπ, σwλ(t))`. The outer arrows are
    `N(σww', π', λ'(t))` and `N(σw, π, λ(t))`.
  - In (ii) all these operators are holomorphic at `s`, `N(ww', π', λ'(s))` is surjective
    onto `I(J, s)`, and `N_σ(s) ≠ 0`.
  - §I.11, printed p. 640, defines `J(π, a, b)` as the image of
    `N(w, π[b] ⊗ ⋯ ⊗ π[a], 0)`, `w` the longest element of `S_p`.
  - §I.8, printed p. 633, says that `N(w, δ, λ(s))` does not depend on `s` when the
    induced representations are realized in spaces independent of `s`, and that its image
    is the submodule `I(J, s)`.
  - §I.8, printed p. 634, defines `N_σ(s)` as the restriction of `N(σ, δ, wλ(s))` to
    `I(J, s)`. §I.11 takes its notation from §I.8 (printed p. 640) and argues as there
    (printed p. 641).
  - The end of the proof, printed p. 643, identifies the image of `N(ww', π', λ'(s))` with
    `I(J, s)`.
- The bound `e(π) = 2 inf_i (1/2 - |v_i|)` is that of MW §I.10, printed p. 639, and
  `e(J) = inf_i e(J_i)` is defined in §I.11, printed p. 640.

## Remarks

- `E(t)` is MW's inclusion of `I(J, t)` in `I(wπ, wλ(t))`, written as an injective
  intertwining map because `J_i` is given up to isomorphism. Each `J_i[t_i]` is realized
  in the induction of `π_i[-b_i + t_i] ⊗ ⋯ ⊗ π_i[b_i + t_i]` through its isomorphism with
  the image of `N(w_i, …)`. Induction in stages then identifies the induction of these
  representations with `I(wπ, wλ(t))`. On `K` this realization does not depend on `t`,
  which is the chart condition.
- MW write `N(σ, π, wλ(s))` for the operator restricted to `I(J, s)`, using `wπ = π`. The
  blocks inside a segment are equal. The Lean keeps the blocks as `wρ`, so the target of
  `N_σ(t)` is `I(σwρ, σwλ(t))`.
- `N(σ, wρ, ·)` itself may have a pole at `wλ(s)`. Holomorphy of `N_σ` at `s` is asserted
  through a presentation `Q` of the restricted family regular at `s`. MW obtain it as
  `N_σ(s) = N(σww', π', λ'(s)) ∘ i(s)`, with `i(s)` a right inverse of
  `N(ww', π', λ'(s))` that is holomorphic at `s` (§I.8, printed p. 634).
- The restrictions are needed because the conclusion concerns the families in `t ∈ ℂ^m`,
  not the families on all of `ℂ^r`.
- (a) and (c) with any `ε ≤ e(J)` are MW's conditions with `e(J)` (take `ε = e(J)`).
- This module states the proposition and does not prove it.
