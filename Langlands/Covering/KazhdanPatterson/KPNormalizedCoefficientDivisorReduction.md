# The normalized coefficients on the root divisors: reduction to normalized operators

The module `Langlands.Covering.KazhdanPatterson.KPNormalizedCoefficientDivisorReduction` proves

`kpNormalizedCoefficientDivisorStatement_of_operators :
  KPNormalizedIntertwiningExistenceStatement → KPNormalizedIntertwiningDivisorStatement →
  KPNormalizedCoefficientDivisorStatement`

(all at the same universe `u`). So the identity `‖t‖^{wν} h₁(ν) = ‖t‖^{w s_α ν} h₂(ν)` of the
normalized intertwining coefficients of `w` and `w s_α` on the root divisors (Kazhdan and
Patterson, *Metaplectic forms*, p. 113) follows from two statements of the module
`Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningOperatorStatement`: the existence of
a family `N` of normalized intertwining operators, and the identity `N (w s_α) = N w` of such
families on the root divisors. The theorem is conditional on these two statements; it does not
prove the target outright. Notation is as on the pages of the two statement modules: `S(λ)` is
the strip `n⟨λ + Re ν, β⟩ > -1` (all positive roots `β`), `N(w)` the positive roots inverted by
`w`, `z_α(ν) = n(νᵢ - νⱼ)` and `‖t‖^{wν} = borelHeightCharacter (fun k => ν (w⁻¹ k)) t`.

## Auxiliary results (namespace `NormalizedIntertwiningOperator`)

- `isOpen_strip`, `convex_strip`: `S(λ)` is open (a finite intersection of open half-spaces) and
  convex (a convex combination of two points of the strip satisfies each strict inequality).
- `eventually_dominant`: the dominance condition `IsKPEisensteinDominant (λ + Re ν)` is open in
  `ν` (finitely many strict inequalities between continuous functions).
- `mem_strip_of_dominant`: the dominant region lies in `S(λ)`. Dominance gives
  `(λ + Re ν)ₖ - (λ + Re ν)ₖ₊₁ > 1`, so by induction on `m - k` the coordinates of `λ + Re ν`
  strictly decrease, and `n((λ + Re ν)ₘ - (λ + Re ν)ₖ) ≤ 0 < 1` for `k < m`.
- `dominant_basePoint`: the point `ν₀` with `ν₀ₖ = -λₖ - 2k` is dominant
  (`λₖ + Re ν₀ₖ = -2k`, consecutive differences `2`).
- `dense_regular`: for a finite set `N` of positive roots and functions `Λ_p`, `Λ'_p` (`p ∈ N`)
  meromorphic on `ℂ` and not identically zero near any point, the set of `ν` at which every
  `Λ_p` is analytic at `1 + z_p(ν)` and every `Λ'_p` is analytic and nonzero at `1 - z_p(ν)` is
  dense. Proof: along the line `x + t v` with `v = NormalizedConstantTerm.genericDirection r`
  (`vₖ = k`), each root expression `z_p` is a nonconstant affine function of `t`, so
  `NormalizedConstantTerm.eventually_root_line` gives the conditions for each `p` for all small
  `t ≠ 0` (for `Λ'_p` applied to the root `(p.2, p.1)`, using `1 + n(ν p.2 - ν p.1) =
  1 - z_p(ν)`); their finite intersection holds for small `t ≠ 0`, and `x + t v → x`.

## Uniqueness of normalized coefficients

`IsKPNormalizedIntertwiningFamily.heightCharacter_mul_eq`. Let `N` be a family of normalized
operators for `μ` (`IsKPNormalizedIntertwiningFamily`), with data `ω`, `λ`, `χ`, `Λ`, `Λ'`, `w`,
`f ∈ 𝓕₀(ω)`, a flat family `F` through `f`, a point `g` with Iwasawa diagonal `t`, and `M`
with `ν ↦ M ν g` meromorphic with domain of holomorphy `DM` and
`I_w(F ν)(g) = ‖t‖^{wν} M ν g` on the dominant region. Let `h` be holomorphic on `S(λ)` with

`(∏_{α ∈ N(w)} Λ_α(1 + z_α(ν))) · M ν g = (∏_{α ∈ N(w)} Λ'_α(1 - z_α(ν))) · h ν`

at the points of `DM ∩ S(λ)` where these values are analytic. Then
`‖t‖^{wν} h(ν) = N w (F ν) g` for every `ν ∈ S(λ)`.

Proof.

1. *On the dominant region.* Fix a dominant `ν`. Both sides are continuous at `ν`: the height
   character is entire (`differentiable_borelHeightCharacter`, composed with the linear map
   `ν ↦ ν ∘ w⁻¹`), `h` and `ν ↦ N w (F ν) g` are holomorphic on the open set `S(λ)`, which
   contains `ν`. By `DivisorPairing.eq_of_eventually_dense`, with the open dense set `DM`
   (from `IsMeromorphicOn`) and the dense set of `dense_regular` for the roots of `N(w)` (the
   completed L-functions are meromorphic on `ℂ`, and do not vanish identically near any point by
   `HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero`), it suffices to check the
   identity at the dominant points `y` near `ν` (dominance is open) that lie in `DM` and in that
   dense set. There, writing `P` and `P'` for the two products, the family gives
   `P · I_w(F y)(g) = P' · N w (F y) g`, the continuation gives `I_w(F y)(g) = ‖t‖^{wy} M y g`,
   and the coefficient identity (applicable since `y ∈ S(λ)`) gives `P · M y g = P' · h y`. Hence
   `P' · ‖t‖^{wy} h y = ‖t‖^{wy} P · M y g = P · I_w(F y)(g) = P' · N w (F y) g`, and `P' ≠ 0`
   since each of its factors is nonzero.
2. *On the strip.* The function `ν ↦ ‖t‖^{wν} h ν - N w (F ν) g` is holomorphic on the open set
   `S(λ)`, hence analytic there
   (`Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn`). It vanishes near
   the dominant point `ν₀` of `dominant_basePoint` by step 1 and the openness of dominance. Since
   `S(λ)` is convex, hence preconnected, the identity theorem
   (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) gives vanishing on `S(λ)`.

## The reduction

`kpNormalizedCoefficientDivisorProperties_of_operators`: for a cover given by restricted-product
cocycle data, `KPNormalizedIntertwiningExistenceProperties` and
`KPNormalizedIntertwiningDivisorProperties` imply `KPNormalizedCoefficientDivisorProperties`.

Proof. Take the data of the target: `μ`, `ω`, `λ`, `χ`, `Λ`, `Λ'`, `α = (i, j)`, `w`,
`f ∈ 𝓕₀(ω)`, continuations `M₁`, `M₂` of `M(w, ν) f` and `M(w s_α, ν) f`, a point `g` with
Iwasawa diagonal `t`, coefficients `h₁`, `h₂`, and `ν ∈ S(λ)` on the divisor. The existence
property gives a family `N` for `μ`. Let `F = flatBorelFamily (kpNumberFieldAdelicProjection D) f`,
a flat family through `f` (`isFlatBorelFamily_flatBorelFamily`). The hypotheses of the target on
`M₁` and `M₂` hold for every flat family and every Iwasawa diagonal, in particular for `F` and `t`.
Uniqueness gives `‖t‖^{wν} h₁(ν) = N w (F ν) g` and `‖t‖^{w s_α ν} h₂(ν) = N (w s_α) (F ν) g`,
and the divisor property, with the root character `χ i j`, gives
`N (w s_α) (F ν) = N w (F ν)`.

`kpNormalizedCoefficientDivisorStatement_of_operators` specializes this to the cover of Kazhdan and
Patterson built from their Hilbert symbol, with the same binders as the three statements.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  source `kazhdan-patterson-1984-metaplectic-forms`, §II.1, pp. 111–113.
