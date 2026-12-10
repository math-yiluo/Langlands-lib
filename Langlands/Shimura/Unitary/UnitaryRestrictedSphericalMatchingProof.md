# Spherical constituents of restricted similitude principal series

`unitaryRestrictedSphericalMatching` proves `UnitaryRestrictedSphericalMatchingStatement D`.
At a rational prime \(p\) unramified in \(K\), suppose the restricted similitude
principal series for \(\xi\) and the unitary principal series for \(\xi'\) have a
common subquotient with a nonzero vector fixed by `unitaryLevel c`. The two
unramified characters give the same base-change eigenvalue multisets at every
place of \(K\) above \(p\).

The proof applies `unitaryRestrictedSphericalMatching_of_parameterUniqueness` to
`unitarySphericalParameterUniqueness D`. The reduction uses the injective
restriction map to realize the given subquotient in the unitary principal
series for `ξ.comp (unitaryTorusInclusion c)`. The uniqueness theorem
then identifies this character's base-change eigenvalues with those for
\(\xi'\). The identity `unitaryBaseChangeEigenvalues_restrict` identifies the
eigenvalues for the restricted character with the original similitude eigenvalues.

The local comparison follows Clozel's comparison of unramified components in §5.2 of
*Représentations galoisiennes associées aux représentations automorphes autoduales
de GL(n)*. [Statement and source](UnitaryRestrictedSphericalMatchingStatement.md)
