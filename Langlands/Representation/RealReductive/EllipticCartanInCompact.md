# The elliptic Cartan in the compact group

This is the elliptic analogue of the inclusion used in `CompactCartanWeylSubgroup`,
for the integral estimate of Wallach, *Real Reductive Groups I* (1988),
§§7.4.3–5, pp. 244–247. We retain the zero group in order to allow a split centre.

`ellipticToK` takes the Cartan subgroup of the zero group into the maximal
compact subgroup. Its image in the linear realization of the latter is
closed by compactness, and `ellipticRangeEquiv` identifies it with the original
subgroup. Membership can also be tested after inclusion into the linear zero
group. Ellipticity puts the zero Cartan Lie algebra inside the compact Lie
algebra. Thus the local logarithms supplied by the abelian Lie subgroup
property in the zero group lie in the compact Lie algebra. The remaining
exponential, commutativity and adjoint identities descend along the inclusion,
giving `isAbelianLieSubgroup_ellipticRange`.
