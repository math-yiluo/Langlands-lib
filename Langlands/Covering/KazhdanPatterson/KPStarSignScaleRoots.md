# Scaling the roots in the quadratic star sign

The scalar formula of Kazhdan–Patterson, *Towards a generalized Shimura
correspondence* (1986), Theorem 2.1 (ii), compares the factors in the root-field
formula of Theorem 2.1 (v). `normalizedFactors_scaleRoots` matches the factors
of a monic polynomial and of the polynomial obtained by scaling its roots.
`scaleRootsAdjoinRootEquiv` identifies the root algebras by sending the new
root to the corresponding scalar multiple of the original root. The
identification preserves the quadratic Hilbert symbol by its norm criterion,
and the Hilbert norm-residue norm formula moves a base-field entry out of
the root-field symbol.

`kpStarSecondEntry` is the second entry in Theorem 2.1 (v), and
`kpStarFactorNorms` records the norms of the two entries. In
`kpStarSignFactor_scaleRoots`, the second entry scales by \(a^{r-1}\).
Bimultiplicativity and the quadratic norm formula express the ratio of
the two signs over the base field.
