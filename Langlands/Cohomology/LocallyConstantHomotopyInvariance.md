# Homotopy invariance of cohomology with locally constant coefficients

This module proves that ordinary sheaf cohomology with coefficients in the sheaf of locally
constant `M`-valued functions is a homotopy invariant of topological spaces. Here `R` is a
commutative ring, `M` an `R`-module and all spaces are objects of `TopCat.{u}`. No separation
hypothesis is used.

## Definitions

- `lcCohomology R M X q` is `ordinaryCohomology X R q` of the sheaf
  `LocallyConstantFunctions.sheaf X R M` of locally constant `M`-valued functions on `X`.
- For a continuous map `f : X ⟶ Y`, `lcPullback R M f q : lcCohomology R M Y q ⟶
  lcCohomology R M X q` is the pullback map `cohomologyPushforwardMap R f q` of
  `TopologicalDerivedSections`, with coefficient map `LocallyConstantFunctions.comapHom R M f`
  (composition of locally constant functions with `f`).
- `prodSnd W F` is the projection `W × F → F` as a morphism of `TopCat`.

## Results

- `lcPullback_id` and `lcPullback_comp`: the pullback is functorial,
  `lcPullback f ≫ lcPullback g = lcPullback (g ≫ f)`. These are the identity and composition
  laws `cohomologyPushforwardMap_id` and `cohomologyPushforwardMap_comp`.
- `isIso_resolutionComparison_injective`: for an additive functor `F` and an injective
  resolution `I`, the comparison map `resolutionComparison F I.ι n` is invertible, by
  `resolutionComparison_eq` with the identity map.
- `isIso_lcPullback_proj`: pullback along the projection `proj X : X × [0,1] → X` is an
  isomorphism. Let `J` be an injective resolution of the locally constant sheaf on the cylinder.
  Its direct image `K = IntervalProjection.pushforwardResolution J` is an injective resolution of
  the locally constant sheaf on `X` (module `IntervalResolution`). The identity
  `K ⟶ proj_* J` lies over the coefficient map, so `resolutionComparison_cohomologyPushforwardMap`
  factors the pullback through the cohomology of global sections. Global sections of the direct
  image are the global sections on the cylinder, so that map is invertible, and both resolution
  comparisons are invertible.
- `lcPullback_level`: pullback along the level `x ↦ (x, t)` is the inverse of pullback along
  the projection, since `level X t ≫ proj X` is the identity. It does not depend on `t`.
- `lcPullback_eq_of_homotopic`: homotopic maps `f g : X ⟶ Y` induce the same pullback. A
  homotopy `F` gives `H : X × [0,1] → Y` with `level X 0 ≫ H = f` and `level X 1 ≫ H = g`, and
  both levels induce the same map.
- `isIso_lcPullback_of_homotopic`: a homotopy equivalence induces an isomorphism, with inverse
  the pullback along the homotopy inverse.
- `isIso_lcPullback_of_isIso`: a homeomorphism induces an isomorphism.
- `isIso_lcPullback_prodSnd`: for a contractible space `W`, pullback along `W × F → F` is an
  isomorphism. The section `x ↦ (w, x)` is a homotopy inverse. The composite
  `W × F → F → W × F` is the product of the constant map at `w` with the identity. It is
  homotopic to the identity through the product of a contraction of `W` with the constant
  homotopy (`ContinuousMap.Homotopy.prodMap`).

This is the classical homotopy invariance of sheaf cohomology with constant coefficients,
proved here from the projection case, in the same way as the vanishing on contractible spaces
in `ContractibleAcyclicity`.
