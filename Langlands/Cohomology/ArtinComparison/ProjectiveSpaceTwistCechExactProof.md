# Proof of the local Čech exactness of `𝒪(d)ᵃⁿ` on `ℙⁿ_Y`

This module proves `ProjectiveSpaceTwistCechExactStatement` (module
`ProjectiveSpaceTwistCechExact`) as the theorem
`Langlands.Cohomology.ArtinComparison.projectiveSpaceTwistCechExact`.

## Statement

Let `Y` be an affine, reduced complex scheme locally of finite type, `π : ℙⁿ_Y ⟶ Y` the
projection, `q : ℕ` and `d ≥ 0` an integer. For every open `V` of `Y(ℂ)`, every point `b ∈ V`
and every Čech cocycle of degree `q + 1` of `𝒪(d)ᵃⁿ` (the analytification of the `d`-th tensor
power `tensorPowModule … (projectiveSpaceTwistingSheaf n Y) d`) for the cover of `(πᵃⁿ)⁻¹(V)` by
the complex points of the standard opens `D₊(x₀), …, D₊(xₙ)`, there is an open `b ∈ V' ⊆ V`
over whose preimage the cocycle is a coboundary.

## Proof

Write `d = D` with `D : ℕ`. The Library's description of `𝒪(D)` used for the analytic
computations is `twistX n D Y`, the pullback of the integral twist along
`ℙⁿ_Y ⟶ ℙⁿ_ℤ`, whose analytification is `twistAn n D Y` (module
`ProjectiveSpaceTwistCoordinates`). The isomorphism

`tensorPowModule (projectiveSpaceOver n Y) (projectiveSpaceTwistingSheaf n Y) D ≅ twistX n D Y`

is `Stacks.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso` followed by
the pullback of an identification of twist indices, as in the proof of
`projectiveSpaceTwistComparison` (module `ProjectiveSpaceTwistComparisonProof`). Applying the
analytification functor and passing to underlying presheaves of abelian groups gives an
isomorphism of presheaves, along which `isLocallyCechExact_of_iso` (module
`LocalCechExactness`) transfers local Čech exactness. The cover
`complexProjectiveSpaceStandardOpen n Y` of the statement is, by definition, the cover
`chartOpenAn n Y` by the complex points of the charts `D₊(X i)`.

For `twistAn n D Y` and this cover, local Čech exactness is
`TwistFrames.isLocallyCechExact_twistAn` (module `ProjectiveSpaceTwistCechTopDegree`), which in
fact gives `V' = V`. Its proof removes the members of the cover from a cocycle one at a time by
homotopies built from regular parts of holomorphic functions in one ratio `X k / X i`
(modules `PuncturedPlaneRegularPart`, `ProjectiveSpaceTwistRegularPart`,
`CechRetractionHomotopy`, `ProjectiveSpaceTwistCechRetraction`), and shows in the top degree that
what is left is zero, by a growth bound and the removable singularity theorem, using `D ≥ 0`.
Holomorphy of these regular parts over the possibly singular base `Y` is proved through
polynomial coordinates on the affine charts (modules `ComplexAffineOpenNormalForm`,
`ComplexAffineOpenCircleIntegral`, `ComplexAffineOpenRegularPart`,
`ProjectiveSpaceChartPolynomialCoordinates`).

The hypothesis that `Y` is reduced is not used by the proof. This is a statement about the
module analytification `complexModuleAnalytification` over the Library's sheaf
`complexHolomorphicRings` of scalar holomorphic functions on complex points, whose germs do not
see nilpotents; this sheaf models the reduced analytic space, and for nonreduced `Y` it differs
from the analytic structure sheaf of SGA 1, Exposé XII, §1.1.

## Relation to the literature

SGA 1, Exposé XII, proof of Théorème 4.2, case 1), computes the Čech cohomology of the
structure sheaf `𝒪` on `B × ℙⁿ(ℂ)`, `B` a ball, for the standard Stein cover by Laurent expansion
of the cochains in the homogeneous coordinates; Serre, *Géométrie algébrique et géométrie
analytique*, n° 13, footnote (4) to Lemme 4, indicates the same direct Laurent computation for
`𝒪` on the absolute `ℙⁿ(ℂ)`. The statement proved here extends that calculation to the twists
`𝒪(d)`, `d ≥ 0`, over the preimage of an arbitrary open of `Y(ℂ)`. The argument is derived from
the Laurent computation but differs from it: the signed retraction homotopies built from regular
parts in one ratio at a time, the growth estimate in the top degree and the removable
singularity argument for `d ≥ 0` replace the expansion in all variables, and no shrinking of `V`
to a ball or embedding of `Yᵃⁿ` into `ℂᴺ` is needed.
