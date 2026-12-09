# Reduction of the exceptional factorization to the second realization

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationReduction`
states that the factorization of the long intertwining integral near an exceptional point,
`KPExceptionalLongIntertwinerFactorizationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationStatement`), follows
from two statements:

- `KPExceptionalStarFactorizationStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPExceptionalStarFactorizationStatement`): the factorization
  in Kazhdan and Patterson's second realization `𝓕_*`. It supplies a preconnected open set `Ω`
  of parameters `ν` that contains `0` and meets the global convergence chamber, and a function
  `E(x, ν)` that is holomorphic in `ν ∈ Ω`, has the law of `𝓕_*`, has rational torus translates
  of finite support, and does not vanish identically at `ν = 0`. Let `ν ∈ Ω` lie in the global
  convergence chamber. Then the height-normalized long intertwining integral `M_ν` lies in
  `𝓕₀(ω₁)`. If moreover every `Λᵢⱼ` is analytic at `zᵢⱼ = n(νᵢ − νⱼ)` and at `1 + zᵢⱼ`, then for
  every `x`

  `(∏_{i<j} Λᵢⱼ(1 + zᵢⱼ)) · Φ M_ν(x) = (∏_{i<j} Λᵢⱼ(zᵢⱼ)) · E(x, ν)`,

  where `Φ` is the average over `H̃_{*,𝔸}` of the inversion formulas below. The identity is
  stated with cleared denominators and makes no claim when these hypotheses fail;
- `KPStarInverseTransferStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPStarInverseTransferStatement`): the inversion formulas
  of printed p. 109 between `𝓕₀` and `𝓕_*`. They are taken in the normalization where `Φ`
  averages against an invariant probability measure, and the printed sum over
  `H*_{n,k} Z*_k \ H*_k` is regrouped as the sum `T` over the rational diagonal torus modulo
  `H_{*,k}`. The first formula says that for `f ∈ 𝓕₀(ω)` and every `g` the family
  `q ↦ Φ f(σ(q) g)` over these classes is summable with sum `f(g)`, that is, `f = T (Φ f)`. The
  second says that `Φ (T W) = W` for functions `W` with the law of `𝓕_*` whose transfer sum is
  finite at every point.

## Declaration

- `KPExceptionalLongIntertwinerFactorizationReductionStatement`, a `Prop`-valued definition in
  the namespace `Langlands.KazhdanPatterson`:

  `KPExceptionalStarFactorizationStatement.{u} → KPStarInverseTransferStatement.{u} →
  KPExceptionalLongIntertwinerFactorizationStatement.{u}`,

  at one universe `u` for the number field `K`.

The module states the implication and does not prove it.

## Mathematical content and provenance

This is the passage between the two realizations in Kazhdan and Patterson's factorization of the
intertwining integrals (*Metaplectic forms*, §II.1, printed pp. 109–110). The factorization
(Proposition II.1.2 with Propositions I.2.3 and I.2.4) is a statement about pure tensors in `𝓕_*`.
The statement `KPExceptionalLongIntertwinerFactorizationStatement` evaluates an intertwining
integral of a section of `𝓕₀` at one point `g`. The scalar `E` of that statement is a finite sum
of values of the second-realization function at rational torus translates of `g`.

Let `E` be the function of the second-realization factorization and `W = E(·, 0)`. The argument
runs as follows.

1. The transfer `V = T W` of `W` is a finite sum at every point, and `Φ V = W` by the second
   inversion formula. Since `W` does not vanish identically, neither does `V`. Choose `g` with
   `V g ≠ 0`.
2. Let `S` be the finite set of classes `q` such that `E(σ(q) g, ·)` does not vanish identically
   on `Ω`. Then `E_g(ν) = ∑_{q ∈ S} E(σ(q) g, ν)` is holomorphic on `Ω`, and `E_g(0) = V g ≠ 0`.
3. Let `ν ∈ Ω` lie in the global convergence chamber, with every `Λᵢⱼ` analytic at `zᵢⱼ` and at
   `1 + zᵢⱼ`; these are the hypotheses of the identity in
   `KPExceptionalLongIntertwinerFactorizationStatement`. Then `M_ν` lies in `𝓕₀(ω₁)`, and the
   first inversion formula gives a summable family `q ↦ Φ M_ν(σ(q) g)` with sum `M_ν(g)`. Scale
   this family by `∏ Λ(1 + z)`. By the second-realization identity at the points `σ(q) g`, the
   scaled terms are `(∏ Λ(z)) · E(σ(q) g, ν)`, and they vanish for `q ∉ S`. Summing the finitely
   supported family gives `(∏ Λ(1 + z)) · M_ν(g) = (∏ Λ(z)) · E_g(ν)`. No division occurs, so
   this holds even when `∏ Λ(1 + z)` vanishes. Let `t` be the diagonal of an Iwasawa
   decomposition of the image of `g`. Restoring the height `‖t‖^{w₀ν}` gives the identity of
   `KPExceptionalLongIntertwinerFactorizationStatement` with `E = E_g`.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. The inverse isomorphisms between the first and second realizations, printed p. 109
  (PDF p. 76); Proposition II.1.2 and the renormalized operator, printed p. 110 (PDF p. 77).
