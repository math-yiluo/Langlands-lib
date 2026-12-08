# Corner minor estimates on the unitary group

`ComplexCompactDirac.corner` is the determinant of the submatrix on the rows and columns
whose indices are at least the given cutoff. The minor agrees with `lowMinor`, so its
behavior under upper triangular left multiplication follows from the trailing-block
determinant formula. Nonvanishing of these determinants gives `CornerNonzero`, the
hypothesis of upper–lower decomposition in `ComplexLowerUnipotentRestriction`.

Cauchy–Binet expresses the identity minor on any fixed row set as the sum of squared
norms of the corresponding minors of a unitary matrix. Each corner therefore has norm
at most one. For a factorization \(k=bL\) with \(b\) upper triangular and \(L\) lower
unipotent, adding column \(j\) to column \(i\) multiplies the \(i\)-th corner by
\(1+L_{ij}\). The new matrix has entries of norm at most two. The determinant bound
by the Leibniz formula yields
\(\lVert L_{ij}\rVert\,\lVert\operatorname{corner}_i(k)\rVert \le 1+n!2^n\).
This adapts the corner argument in `RealCompactDiracCorner` to complex entries and the
conjugate transpose. The bound controls the lower unipotent coordinate near the
boundary of the cell.
