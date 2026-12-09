# Finite unramified compatibility of the Moy–Prasad comparison

This states the finite unramified compatibility in Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1(1), pp. 474–476.
It takes parahoric building data `P` for `G` over `F` and `Q` for the
scalar extension of `G` to the finite unramified field `l`. On each
side the statement assumes the apartment axioms and the centralizer
order condition for the minimal congruent filtration. The depth
groups use that torus filtration. `MoyPrasadModelStatement` supplies
the smooth depth models whose Lie lattices give the two Lie filtrations.

Given a base apartment point `x`, lift it to the maximal unramified
building of `G`. The common coefficient tower identifies the upper
buildings by a chart isomorphism under the tower map on rational points.
`UnramifiedLiftPointsMatch` requires the image of the lift of
`q • Q.apartmentMap y` under this identification to be the lift of `x`,
where `q` is a rational point over `l` and `y` is a point in the finite-field
apartment. In the coordinates at `y`, the point map
first extends scalars and then conjugates by `q⁻¹`. The Lie map first
extends scalars and then applies the differential of this conjugation.
These same maps preserve and reflect membership in each depth group and
Lie lattice.

For `0 < r ≤ s`, any of the three hypotheses in `MoyPrasadAlternative`
gives a surjective homomorphism from the depth-`r` group over `F` to the
Lie quotient, with kernel the depth-`s` group. The same homomorphism is
compatible with a surjective homomorphism with the corresponding
kernel over every finite unramified extension.
`MoyPrasadHom.Commutes` expresses agreement of the induced comparison
square on group and Lie representatives.
