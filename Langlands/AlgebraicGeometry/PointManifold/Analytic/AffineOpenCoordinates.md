# Regular coordinates on an affine open of a smooth complex scheme

Let `T` be a scheme over `Spec ℂ` and `W` an open of `T`, with open subscheme
`openOver ℂ T W` and inclusion `openOverι ℂ T W`. Write `A` for its coordinate ring
`AffineCoordinateRing ℂ (openOver ℂ T W)`, a `ℂ`-algebra when `W` is affine.

## Definitions

- `sectionsCoordEquiv W : Γ(T, W) ≃+* A` is the restriction isomorphism
  `W.ι.appLE W ⊤ _` (an isomorphism by Mathlib's instance in
  `Mathlib.AlgebraicGeometry.Restrict`).
- `coordValue W x p` is the value at the complex point `p` of `T` of the section over
  `W` corresponding to `x ∈ A`. It is `localValue`, so it is `0` when `pt p ∉ W`.

## Statements

- `coordValue_comp`: for a complex point `r` of the affine open subscheme,
  `coordValue W x (r ≫ openOverι) = regularEvaluation r x`. This restates
  `localValue_openOver`.
- `coordValue_aeval`: at points `p` with `pt p ∈ W`, the value of a polynomial expression
  `F(a)` in elements `a j ∈ A` is `F` evaluated at the values of the `a j`. The point
  lifts to the open subscheme (`exists_rationalPoint_lift`), and regular evaluation is
  a `ℂ`-algebra map.
- `comp_openOverι_injective`: complex points of the open subscheme are determined by
  their images in `T` (`isOpenEmbedding_rationalSchemePointMap`).
- `contMDiffAt_coordValue`: for `T` smooth, coordinate values are analytic at the
  points over `W` (`contMDiffAt_of_pointEval`).
- `isClosedEmbedding_coordinates`: if `a : Fin m → A` generates `A` as a `ℂ`-algebra,
  then `r ↦ (regularEvaluation r (a j))_j` is a closed embedding of the complex points
  of the affine open subscheme into `ℂ^m`. The topology on these points is the affine
  evaluation topology (`rationalPointTopology_eq_rationalSchemeTopology`). Under
  `affineSchemePointHomeomorph` the map becomes evaluation of algebra maps on
  generators, a closed embedding by `finiteCoordinateClosedEmbedding_proof`.
- `derivation_apply_eq_zero`: for `W` affine and a complex point `e` over `W`, a point
  derivation of the stalk at `pt e` along `Picard.pointEval` vanishes if it vanishes on
  the germs of all sections over `W`. The stalk is the localization of `Γ(T, W)` at the
  prime of `pt e` (`IsAffineOpen.isLocalization_stalk`). Write a germ as `x / y` with
  `y` invertible in the stalk. Then the Leibniz rule for `(x / y) · y = x`, together
  with `pointEval y ≠ 0`, gives the claim.
- `injective_fderiv_coordValue`: let `T` be smooth of relative dimension `N`, `M` a
  complex analytic manifold modelled on `ℂ^n`, and `s : M → T(ℂ)` analytic with
  injective manifold derivative at `x₀`, where `pt (s x₀) ∈ W` and `W` is affine. Let
  `a : Fin m → A` generate `A` (`MvPolynomial.aeval a` surjective). Then in the chart of
  `M` at `x₀` the map `x ↦ (coordValue W (a j) (s x))_j` has injective Fréchet
  derivative at the chart image of `x₀`.

## Proof of `injective_fderiv_coordValue`

Let `z₀` be the chart image of `x₀` and `γ(t) = s(chart⁻¹(z₀ + t))`. The manifold
derivative of `γ` at `0` is that of `s` at `x₀`. This follows from the chart description
of manifold derivatives (`hasMFDerivAt_iff_chart`) and the chain rule. By
`curveDerivationMap_injective`, `v ↦ curveDerivationMap γ v` is then injective. Let `v`
lie in the kernel of the derivative of the coordinate map `u`. For a section
`c = F(a)` over `W`, near `0` the function `t ↦ localValue T W c (γ t)` equals
`F ∘ u ∘ (z₀ + ·)` (`coordValue_aeval`). By the chain rule its derivative in the
direction `v` is `0`. Hence the derivation `curveDerivationMap γ v` vanishes on germs of
sections over `W`, so it vanishes by `derivation_apply_eq_zero`. Injectivity then gives
`v = 0`.
