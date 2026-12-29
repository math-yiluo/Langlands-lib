# Local constancy on the domain of a centralizer norm section

For a regular matching row of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, the right side
of the transfer identity sums orbital integrals with transfer factors.
This module gives a local constancy criterion for that sum near a
rational match, on the auxiliary centralizer slice. It is an internal
step in the nonarchimedean problem of I.4.11(i), pp. 95–96.

`LocalMatching.SliceVariation` requires the root and pairing data of
[FactorVariation](FactorVariation.md) at the central parameter of each
`NormTrack` on a compact Hausdorff space in the field's universe. The
target points must vary continuously and the source and target points
must each stay in the corresponding centralizer slice through the
central parameter. This condition is an input to the construction.

Take a [NormLift](NormLift.md) over a characteristic-zero
nonarchimedean local field. Two rows in its domain are on the same
auxiliary slice. Indeed, their differences from the original auxiliary
point project into the neutral centralizer. The `fixes` property of the
projection places those differences in the full centralizer upstairs,
and `Same.rational` identifies the centralizers. Taking the quotient
of the two differences gives the pairwise claim.

For a continuous family of rows in the domain on a compact Hausdorff
space, `NormLift.branch` constructs a branch at any parameter under
`SliceVariation`. [NormSection](NormSection.md) gives a continuous
distinguished match, common diagrams and an enumeration of the rational
classes. Joint conjugacy puts each track in its source slice. The orbit
estimates in [NormSlice](NormSlice.md) give properness on these tracks,
so the variation hypothesis applies to the resulting norm tracks.

For a fixed test, `locallyConstant_row` tests openness of the inverse
image of each set of values by continuous maps from compact Hausdorff
spaces. The row domain is compactly generated as a subspace of a
second-countable space. On each test space the branch just constructed
gives local constancy by `Branch.constant`, using matching covariance
and the matching sum formula. Finally `near_row` uses the relative
neighborhood from `NormLift.nearby` to obtain equality with the central
row at all sufficiently close strong rows in the auxiliary slice.
