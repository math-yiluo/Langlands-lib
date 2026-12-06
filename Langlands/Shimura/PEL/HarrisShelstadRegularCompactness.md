# Compactness of conjugators for separated Harris diagonal spectra

`harrisSeparatedDiagonalConjugatorCompactness` bounds the norm-one
conjugators that take diagonal Harris points into a compact set. The diagonal
tuples range over a compact set and have pairwise distinct entries at every
real place. A single compact set contains all the conjugators.

At a real place write \(Y=X^{-1}\operatorname{diag}(d)X\) for the conjugated
matrix. The Lagrange polynomial with value one at \(d_i\) and zero at the other
entries evaluates at \(Y\) to \(X^{-1}E_{ii}X\), where \(E_{ii}\) is the
diagonal matrix unit. The proof uses `indexProduct_diagonal` and
`indexProduct_conj` for the polynomial numerator. The denominators stay
nonzero on the compact set of injective tuples. The projection entries are
continuous in the diagonal tuple and the conjugated matrix, so they are
uniformly bounded there.

For a norm-one conjugator \(X\), its inverse is its signature adjoint up to
the multiplier sign. In particular,
\(\lvert(X^{-1}E_{ii}X)_{jj}\rvert=\lvert X_{ij}\rvert^2\).
This bounds all entries of the conjugator from the projection entries. The
proof bounds the matrix operator norm by the row sums and applies
`isCompact_of_isClosed_of_pointMatrices_norm_le` to the resulting closed
matrix norm ball on the real slice.
