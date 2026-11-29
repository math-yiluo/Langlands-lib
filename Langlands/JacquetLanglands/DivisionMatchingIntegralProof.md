# Haar integral comparison for matching functions

`divisionMatchingIntegral` proves `DivisionMatchingIntegralStatement` at an
arbitrary field and division algebra universe `u`. The proof chooses
representatives of conjugacy classes of rational tori on the split side and
retains those containing a regular elliptic point. For each retained torus,
`regularEllipticCorrespondence` supplies a division unit corresponding to
that point. The centralizer isomorphism gives a division-side Weyl map using
the same torus parameters as the split map.

The split images partition the regular elliptic set by
`ordinaryWeylOrbitDecomposition`. The proof uses `exists_corresponds` to
associate a regular elliptic matrix to each regular division unit. For
corresponding elements, membership in a split orbit image is equivalent to
membership in the paired division image. This transfers both coverage and
disjointness to the division side. The split images are open and nonempty,
so second countability gives a countable index set.

Each supported Haar integral is the sum of its integrals over the respective
orbit images. `DivisionWeylTorusMatch.integral_eq_on_orbitImages` identifies
the two summands at each index using the weighted Weyl pushforwards and the
matching orbital integrals. The argument applies the ordinary Weyl formula
of Deligne–Kazhdan–Vignéras (1984, A.3, pp. 55–56) with the elliptic torus
comparison of Badulescu (2002, §6, pp. 745–746). The source references are
listed with the [integral statement](DivisionMatchingIntegralStatement.md).
