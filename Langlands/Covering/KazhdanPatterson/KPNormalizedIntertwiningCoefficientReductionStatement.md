# The normalized intertwining coefficients from the normalized intertwining operators

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientReductionStatement`
states, in the namespace `Langlands.KazhdanPatterson`, one `Prop`-valued definition:

`KPNormalizedIntertwiningCoefficientReduction : Prop :=
  KPNormalizedIntertwiningExistenceStatement.{u} → KPNormalizedIntertwiningCoefficientStatement.{u}`

Both sides quantify over number fields `K : Type u` at the same universe `u`. This file states the
implication and does not prove it.

## The two statements

Both concern the Borel Eisenstein series on the cover of `GL_r(𝔸_K)` of Kazhdan and Patterson built
from their Hilbert symbol (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`, with the rational
splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift` and every injective character
`ε : μ_n(K) →* ℂˣ`), an additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`, a
quasicharacter `ω` with real exponent `λ`, root characters `χ_α` of the positive roots
`α = (i, j)`, `i < j`, completed L-functions `Λ_α` of `χ_α` and `Λ'_α` of `χ_α⁻¹`, a permutation
`w`, `z_α(ν) = n(νᵢ - νⱼ)`, `N(w) = {(i, j) : i < j, w j < w i}`, a section `f ∈ 𝓕₀(ω)` and the
strip `S(λ) = {ν : n⟨λ + Re ν, β⟩ > -1 for every positive root β}`.

- `KPNormalizedIntertwiningExistenceStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`): for every such
  `μ` there is a family `N` of maps on functions on the cover satisfying
  `IsKPNormalizedIntertwiningFamily`: for every flat family `F` through `f` and every point `g`,
  `ν ↦ N w (F ν) g` is holomorphic on `S(λ)`, and on the dominant region (`λ + Re ν - ρ` in the
  open dominant chamber), wherever the values of the `Λ_α` and `Λ'_α` below are analytic,
  `(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · I_w(F ν)(g) = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) · N w (F ν) g`.
- `KPNormalizedIntertwiningCoefficientStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningCoefficientStatement`): for every
  continuation `M` of the intertwining integral and every point `g` there is a function `h`
  holomorphic on `S(λ)` with
  `(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · M(ν, g) = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) · h(ν)` at every
  `ν ∈ S(λ) ∩ DM` where the values of the `Λ_α` and `Λ'_α` are analytic. A continuation is a
  function `M` with `I_w(F ν)(g) = ‖t‖^{wν} M(ν, g)` on the dominant region (for every flat family
  `F` through `f` and every Iwasawa diagonal `t` of `g`) such that, for each `g`, `ν ↦ M(ν, g)` is
  meromorphic on the whole parameter space `ℂʳ` with domain of holomorphy `DM`
  (`IsMeromorphicOn`, module `Langlands.Analysis.Meromorphic.AnalyticSystems`): `DM` is open and
  dense, `M(·, g)` is holomorphic on `DM`, and every point of `ℂʳ`, inside `DM` or not, has a
  connected open neighborhood `W` with holomorphic functions `a` and `b` on `W`, `a` not
  identically zero on `W`, such that `a · M(·, g) = b` on `W ∩ DM`. This local quotient across
  the points outside `DM` is essential: a function that is merely holomorphic on an open dense
  set could take unrelated values on different components of `DM`, and the conclusion would fail
  for it.

## Mathematical origin

Kazhdan and Patterson (*Metaplectic forms*, §II.1, p. 112) write the global intertwining operator
as `I_w = ∏_{α > 0, wα < 0} L(‖·‖ ω_α^{-n}) / L(‖·‖ ω_α^{n}) · ⊗_v I''_{w,v}`, with local normalized
operators `I''_{w,v}` that are holomorphic in the strip by the local analysis of §I.2 and §I.6
(Propositions I.2.3, I.2.4 and I.6.1); with the completed L-functions of Tate the ratio is
`∏_{α ∈ N(w)} Λ'_α(1 - z_α) / Λ_α(1 + z_α)`. The existence statement records the operator
`N w = ⊗_v I''_{w,v}` through this identity on the dominant region, where the integral converges.
The coefficient statement is the same factorization for an arbitrary continuation of the
intertwining integral, with normalized coefficient `h(ν) = ‖t‖^{-wν} · N w (F ν) g`. Passing from
the first to the second is complex analysis. Because `M(·, g)` is meromorphic on all of `ℂʳ` and
each `Λ_α` and `Λ'_α` is meromorphic on `ℂ`, the cross-multiplied expression
`(∏ Λ_α(1 + z_α)) · M(·, g) − (∏ Λ'_α(1 - z_α)) · h` is, near every point of the strip, a local
quotient of holomorphic functions. On the dominant region, where `DM` meets the common regular
locus of the root factors, it vanishes by the identity of the existence statement and the
comparison of `M` with the integral. The strip `S(λ)` is convex, hence connected, so the identity
theorem makes the expression vanish at every point `ν ∈ S(λ) ∩ DM` where the values of the `Λ_α`
and `Λ'_α` are analytic, which is the conclusion of the coefficient statement. The implication
isolates this step from the construction of the normalized operators.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms` (PDF page = printed page − 33): §II.1, the
  normalization of the intertwining operators and the operators `I''_{w,v}`, pp. 110–112;
  Propositions I.2.3, I.2.4 and I.6.1.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), 3–26,
  source `tate-1979-number-theoretic-background`: §3.1 and §3.5, completed L-functions of Hecke
  characters and their functional equation.
