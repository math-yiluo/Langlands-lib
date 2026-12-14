# Contraction in local unit groups and their locally split covers

For a nonarchimedean local field $F$, `contractionExponent F` chooses a
positive integer with image of valuation less than one. Indeed, the sequence
of natural numbers lies in the compact ring of integers. In the compatible
norm from `LocalGalois.localNormedField` a subsequence converges, so successive
differences eventually have norm less than one. Taking the difference of the
corresponding indices gives the positive integer even in positive characteristic.

For a finite-dimensional algebra over $F$ with its module topology, use
`regularPrincipalUnits` from `Langlands.Shimura.ProPLevels` at radius $1/2$.
The preceding norm inequality gives convergence of the iterates of this
power map to the identity on that open subgroup, by
`isTopologicallyPTorsion_regularPrincipalUnits`. This proves
`HasPowerContraction` for the unit group and in particular for the general
linear group.

For `LocalSplitData` over the general linear group, the lift is a continuous
open homomorphism on a subgroup with the specified cover topology. Apply
`HasPowerContraction.of_open_map` to obtain contraction on the cover.
