# The Kazhdan–Patterson quotient by positive scalars

`kpSplitCentreQuotientProjection` maps the adelic covering group modulo its lifted positive
scalars to the determinant-norm-one subgroup of the adelic matrix group. The construction uses
the normalized idelic determinant and applies in positive rank. It fixes linear projections
that already have determinant norm one and preserves every finite-place matrix.

For \(r>0\), the determinant norm of a positive scalar \(t\) is \(t^{r[K:\mathbb Q]}\).
Taking the corresponding positive root gives a continuous scalar section of the determinant
norm. Multiplying by the inverse of this scalar normalizes an adelic matrix to determinant
norm one. The scalar and normalized matrix give product coordinates, so normalization is a
continuous open surjection. It kills the defining generators of `kpSplitCentreLift` when
composed with the covering projection.

With finite coefficients killed by \(n\), the scalar section has a continuous homomorphic
lift by `IsFiniteCentralCovering.existsUnique_lift_of_powers`. Positive powers are
homeomorphisms of the positive units, with inverse given by the corresponding real root.
Two elements over the same scalar have equal \(n\)-th powers by centrality and the coefficient
exponent. Surjectivity of the positive \(n\)-th power map shows that the image of the lifted
section is exactly `kpSplitCentreLift`. Its image is the closed set of elements recovered
by lifting their projected determinant norm. This gives a Hausdorff quotient.

If a quotient class projects to the identity, its representative has scalar linear image.
Removing the lifted scalar gives a coefficient representative of the same class. The kernel
is therefore finite, and `isProperMap_groupHom_of_finiteKernel` gives properness of the
quotient projection.

This construction supplies the quotient geometry for the simple trace formula in
Flicker–Kazhdan, *Metaplectic correspondence*, §18, printed pp. 81–83.
The lift and properness arguments use the Library's finite central covering results.
