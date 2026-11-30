# Lie lattices of the root models of roots without higher multiples

Lean module: `Langlands.Geometry.Building.RootModelLieImage`.

Let `P : ParahoricBuildingData G` over a nonarchimedean local field `F`, with maximal unramified
extension `K = inertiaFixedField F`, and let `ψ` be an affine root whose derivative `a` has no
higher multiples. This module derives the identity `Lie(𝒰_ψ) = θ(𝒰_ψ(𝒪_F))`
(`RootModelLieImage`, module `Langlands.Geometry.Building.RootGroupPointLie`) for the chosen root
model `𝒰_ψ` from a description of its integral points over the integers of `K`: these must be the
points whose coordinates, in the weight coordinates of `U_a` extended to `K`, lie in `B · 𝒪_Kⁿ`
for an invertible matrix `B`. Compare Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), §C.2.2 and §C.5.4. The argument is internal.

- `vectorLieCoordinates_vectorPointLieEquiv_rationalAffinePointsEquiv he g`: the Lie coordinates
  of the Lie vector attached to a rational point `g` by `vectorPointLieEquiv` are the coordinates
  of `g`.
- `ParahoricBuildingData.rootModelLieImage_of_coordinateLattice hU hP ψ hhigh B hB`: if the
  integral points of `(P.affineRootModel hU hP ψ).baseChangeUnramified` are the points with
  coordinates in `B · 𝒪_Kⁿ` (in `vectorBaseChangeCoordinates` of the weight coordinates
  `rootGroupWeightCoordinates`), then `P.RootModelLieImage hU hP ψ hhigh`. Proof: apply
  `IntegralModel.mem_lieLattice_iff_rationalCoordinateVector` with `R = 𝒪_F`,
  `A = fixedFieldIntegers F`, the intersection property
  `IntegralModel.unramifiedIntegerRange_intersection`, the smooth homomorphism extension over the
  unramified integers `IntegralModel.fixedField_hasSmoothHomExtension`, and smoothness
  `affineRootModel_isSmooth`; then identify the Lie coordinates of `rootGroupPointLie g` with
  the coordinates of `g` by the first lemma.

The module fixes the `𝒪_F`-algebra structure on `fixedFieldIntegers F` given by the extension of
valuations (`Valuation.HasExtension.instAlgebraInteger`) as a local instance.
