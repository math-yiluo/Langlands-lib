# Exponents along the central split part

Module `Langlands.Representation.RealReductive.CentralSplitExponent`.

Let `P` be a parabolic pair of a linear real reductive group `R`, with split part `𝔞` and
complexified dual `𝔞*_ℂ = P.ComplexDual` (the real linear maps `𝔞 → ℂ`). The split component
`𝔰` of the Lie algebra of the group maps into `𝔞` by `P.centralSplitInclusion`; write `𝔞_G` for
its image. This module splits `𝔞*_ℂ` along `𝔞_G`. A covariant test function has a central
character on `A_G = exp 𝔰`, which fixes the restriction of the exponent `ν` to `𝔞_G`, and the
remaining freedom in `ν` is an exponent vanishing on `𝔞_G`. These affine slices `ν₀ + η`,
`η ∈ P.centralSplitAnnihilator`, are the parameter spaces of the second part of
`InducedTraceHolomorphyStatement`. Through the coordinates below they also give the
parameters `ℂ^k` of the families in the Library's analytic trace expansion for the Harris
similitude group, `HarrisAnalyticTraceExpansionStatement` (see
`Langlands.Representation.RealReductive.Bridge.HarrisAnalyticTraceExpansion`). Clozel–Delorme
(*Le théorème de Paley-Wiener invariant pour les groupes de Lie réductifs II*, Ann. Sci. ÉNS 23
(1990), §5.2, printed p. 212) recall the generation of the Grothendieck group by basic
representations only for groups with compact centre, where `𝔞_G = 0` and no such splitting is
needed. The splitting along the trace form is a construction of the Library. It is elementary
linear algebra, used to pass to groups with a central split component such as the Harris
similitude group.

## The decomposition `𝔞 = 𝔞_G ⊕ 𝔞^G`

- `splitTraceForm` is the trace form `B(H, H') = Tr(L_{H H'})` (`traceForm`) on `𝔞`, with
  `splitTraceForm_apply`.
- `traceForm_self_pos_of_mem` in `SplitTracePositivity` gives `B(H, H) > 0` for nonzero `H ∈ 𝔞`. Elements of `𝔞` are fixed by
  the positive involution `†` (`ParabolicPair.dagger_eq`), so the positive symmetrized form
  `involutionTraceForm R.dagger` (`involutionTraceForm_self_pos`) equals `2 B(H, H)` at `H`.
- `splitTraceForm_isRefl`: `B` is symmetric (`traceForm_comm`).
- `centralSplitRange` is `𝔞_G`. `centralSplitOrthogonal` is its orthogonal complement `𝔞^G` for
  `B`. `mem_centralSplitOrthogonal_iff`: `H ∈ 𝔞^G` exactly when `traceForm H X = 0` for every
  `X ∈ 𝔰`. This is the condition used in `BasicImaginaryTemperedStatement`.
- `isCompl_centralSplitRange`: `𝔞_G` and `𝔞^G` are complementary. The restriction of `B` to
  `𝔞_G` is nondegenerate because `B` is positive definite
  (`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate`).

## The parametrization of exponents vanishing on `𝔞_G`

- `centralSplitRank` is `k = dim_ℝ 𝔞^G`. `centralSplitBasis` is a real basis `e` of `𝔞^G`.
  `centralSplitCoord l` is the real linear form on `𝔞` sending `H` to the `l`-th coordinate
  of its component in `𝔞^G` along `𝔞_G`. It vanishes on `𝔞_G`
  (`centralSplitCoord_centralSplitInclusion`).
- `centralSplitExponentMap : ℂ^k →ₗ[ℂ] 𝔞*_ℂ` sends `z` to `H ↦ ∑_l z_l c_l(H)`, where `c_l` is
  `centralSplitCoord l` (`centralSplitExponentMap_apply`). Its values vanish on `𝔞_G`
  (`centralSplitExponentMap_mem`). On imaginary parameters `z = i y`, `y ∈ ℝ^k`, its values
  are purely imaginary on all of `𝔞` (`centralSplitExponentMap_I_mul_re`).
- `centralSplitExponentCLM` is the same map, as a continuous linear map into
  `P.centralSplitAnnihilator`. The domain is finite-dimensional
  (`LinearMap.toContinuousLinearMap`).

## The part of an exponent along `𝔞_G`

- `centralSplitPart ν` is `ν_G = ν ∘ pr`, where `pr` is the projection of `𝔞` onto `𝔞_G` along
  `𝔞^G`. It agrees with `ν` on `𝔞_G` (`centralSplitPart_centralSplitInclusion`) and vanishes on
  `𝔞^G` (`centralSplitPart_eq_zero`).
- `eq_centralSplitPart_add`: `ν = ν_G + centralSplitExponentMap z` with `z_l = ν(e_l)`. Write
  `H = pr H + pr' H`, with `pr'` the projection onto `𝔞^G`. Expanding
  `pr' H = ∑_l c_l(H) e_l` in the basis gives `ν(pr' H) = ∑_l ν(e_l) c_l(H)`.
