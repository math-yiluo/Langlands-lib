# Polar integrability of compact-finite matrix coefficients

`memLp_compactFiniteCoefficients_iff_harrisBallBoost` compares two \(L^p\)
conditions for a continuous unitary inner product representation of the Harris
unitary group, for \(0<p<\infty\). All compact-finite matrix coefficients
belong to \(L^p\) for Haar measure exactly when their restrictions along the
split ray belong to \(L^p\) for `harrisBallRadialMeasure (r + 1)`.

`memLp_compactSubrepresentationCoefficients_iff_harrisBallBoost` proves the
equivalence for the coefficients between any two finite-dimensional
compact-invariant subspaces. Each compact-finite vector lies in such a
subspace, so the subspace comparison gives the comparison for all
compact-finite vectors.

`compactCoefficientNorm` is the Hilbert–Schmidt norm of the coefficient matrix
in orthonormal bases of these subspaces. Parseval's identity for the orthogonal
projections shows that its value is independent of the bases. Compact
translations act by unitary changes of basis, so the norm is compact
bi-invariant. Each matrix entry is bounded by the norm, and the sum of the
absolute values of the entries bounds the norm. Expanding vectors in the two
bases expresses their coefficients as finite linear combinations of entries.
The polar integral applied to the \(p\)-th power of the norm then transfers
integrability in either direction.
