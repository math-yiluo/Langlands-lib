# Normalized presentations for irreducible admissible archimedean blocks

The module proves that presentations of the unnormalized operators `M(σ, π, ·)` give
presentations of the normalized operators `N(σ, π, ·) = r(σ, π, ·)⁻¹ M(σ, π, ·)` of
Mœglin–Waldspurger (1989), §I.1, printed p. 607, for all irreducible admissible blocks of
`GL_N(ℝ)` or `GL_N(ℂ)` and every permutation `σ`.

## Results

- `parameterExponentBound ds` is a common bound `E` for `|Re t_x| + |Re t_{x̃}|` over the
  blocks `x` of the parameter lists `ds i` and their contragredients `x̃`
  (`le_parameterExponentBound`).
- `exists_normalizingNumerator_ne_zero`: if every pair `L`-factor `L(z, xs × ys)` of the
  parameter system `S` is regular whenever `Re z + Re t_x + Re t_y > 0` for all blocks `x`
  of `xs` and `y` of `ys`, then the numerator `normalizingNumerator S σ ds` of
  `r(σ, π, ·)`, the product over the inversions `(i, j)` of `σ` of the entire functions
  `L(1 + s_i - s_j, π_i × π̃_j)⁻¹` (the denominators of the pair `L`-factors), does not
  vanish at some point.
- `exists_normalizedPresentation_of_parameters`: given presentations of the unnormalized
  operators for every Haar measure (`UnnormalizedPresentationExistenceFor F`), entire
  `ε`-factors, the regularity of the pair `L`-factors above, and block parameters `ds` of
  irreducible admissible blocks `π`, there is a normalized presentation of `N(σ, π, ·)` for
  the character `ψ_a`, for every `σ`.
- `exists_realNormalizedPresentation` and `exists_complexNormalizedPresentation`: the same for
  `realParameterSystem` and `complexParameterSystem`, assuming only
  `UnnormalizedPresentationExistenceFor ℝ`, respectively `UnnormalizedPresentationExistenceFor ℂ`.

## Proof

At the point `t_i = -2 E i` every inversion `(i, j)` of `σ` has `i < j`, so
`Re(1 + t_i - t_j) = 1 + 2E (j - i) ≥ 1 + 2E`, which exceeds `-(Re t_x + Re t_y)` for every
block `x` of `ds i` and every contragredient block `y` of `ds j`. Each factor of
`normalizingNumerator S σ ds` is then nonzero by the regularity hypothesis.

For the normalized presentation, take the presentation `P₀` of `M(σ, π, ·)` for the
self-dual measure `S.selfDualMeasure a` of `ψ_a`. Its denominator is entire and not
identically zero, so the points where it does not vanish are dense in `ℂ^m`
(`Langlands.Analysis.SeveralComplex.dense_ne_zero`). The numerator of the normalizing
factor is continuous, so the points where it does not vanish form an open set, nonempty by
the previous result. Hence some point is regular for `P₀` and zero-free for the numerator,
and `normalizePresentation` with `normalizePresentation_isNormalized` turns `P₀` into a
normalized presentation.

For `ℝ` and `ℂ` the block parameters exist by `exists_realBlockParameters` and
`exists_complexBlockParameters` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence`), the
`ε`-factors are entire by `realPairEpsilon_differentiable` and
`complexPairEpsilon_differentiable`, and the pair `L`-factors are regular in the right
half-plane by `realPairLFactorRightHalfPlaneRegularity` and
`complexPairLFactorRightHalfPlaneRegularity`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed p. 607: the normalization `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, where
`r(σ, π, s)` is the product over the inversions `(i, j)` of `σ` of
`L(s_i - s_j, π_i × π̃_j) / (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))`. The
existence argument above is internal to the Library's notion of a presentation.
