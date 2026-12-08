# The matrix Weyl discriminant detects repeated complex eigenvalues

`ComplexWeylDiscriminantRegularityStatement` identifies the nonvanishing locus of the matrix Weyl discriminant in \(\mathrm{GL}_n(\mathbb C)\) with the matrices whose characteristic polynomials have simple roots.

The proof uses cyclic triangularization to conjugate \(g\) to an upper triangular matrix \(t\). In the matrix-unit basis ordered lexicographically by increasing row and decreasing column, \(\operatorname{Ad}(t)-1\) is upper triangular. Indeed its entry from \(E_{k\ell}\) to \(E_{ij}\), apart from the identity term, is \(t_{ik}(t^{-1})_{\ell j}\), so it can be nonzero only if \(i\le k\) and \(\ell\le j\). The diagonal entries are \(t_{ii}/t_{jj}-1\). This gives the same characteristic polynomial for the adjoint operator minus the identity as for the diagonal matrix with entries \(t_{ii}\).

Conjugacy invariance and `weylDiscriminant_diagonalUnits` now give the product \(\prod_{i\ne j}(1-t_{ii}/t_{jj})\) for the discriminant of \(g\). The characteristic polynomial of \(g\) has roots \(t_{ii}\) with multiplicity. The product is nonzero precisely when these diagonal entries are pairwise distinct.
