# Permutation representatives of the relative Weyl group

The matrix model of a Borel realizes each element of the torus normalizer as a family of
monomial matrices. This module identifies the permutation part of these matrices on the
relative Weyl quotient and constructs representatives in the hyperspecial group and in
the levels of the standard Levi subgroups.

## The permutation homomorphism

In the namespace `PrincipalSeries.BorelData.MatrixModel`, the theorem
`weylPerm_mk_of_monomial` reads the permutation of the class of a normalizer element from
any monomial expression for its matrix component. The chosen representative and the given
element differ on the right by a centralizer element. The matrix model identifies that
centralizer with the diagonal torus. Multiplying by its diagonal matrix changes the unit
coefficients while preserving the permutation, which is determined by the nonzero positions.

Conversely, `mk_eq_mk_of_monomial_perm` shows that normalizer elements with the same
permutation in each factor have equal Weyl classes. Their quotient is diagonal in each
factor and hence belongs to the torus. This gives `weylPerm_injective`. The monomial
product law, obtained by commuting a permutation matrix past a diagonal matrix, gives
`weylPermHom` from the relative Weyl group to the product of the permutation groups.

## Compact representatives

For a similitude model, `MatrixChart.isMirrorFamily_weylPerm` shows that the permutations
attached to a Weyl class commute with the involution of factors and the reversal of
coordinates. The block-preservation theorem for the standard Levi follows from the
vanishing of the monomial entries outside its blocks.

The corresponding permutation matrices define `weylRepresentative` in the full group.
When the permutations preserve the Levi blocks, the same matrices give
`leviPermRepresentative` in that Levi. Both representatives belong to the relevant
compact open level. The permutation-part homomorphism identifies their classes by
`weylPerm_permRepresentative` and `weylPerm_leviPermRepresentative`. In particular,
`classOf_weylRepresentative` and `classOf_leviWeylRepresentative` give sections of the
Weyl class maps as functions. The identities `permElement_one` and `permElement_mul`
also record multiplication at the level of the permutation matrices.

The construction uses the monomial normalizer and centralizer computations of
`PrincipalSeriesMatrixBruhat`, the support formulas of `SimilitudeWeylPermutation`,
and the permutation matrices of `PrincipalSeriesMirrorPermutations`. It gives the
matrix representatives used in the spherical intertwining calculation of
Casselman, *The unramified principal series of p-adic groups I. The spherical function*,
Compositio Math. 40 (1980), §3.
