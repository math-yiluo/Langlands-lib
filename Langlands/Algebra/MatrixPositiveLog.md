# The positive real matrix logarithm

The module `Langlands.Algebra.MatrixPositiveLog` uses the real continuous
functional calculus with the Euclidean operator norm on real matrices.
The map `conjDiagonal` sends a family of scalars to the diagonal matrix
in a chosen unitary basis. It preserves the sup norm on the scalars.
For a symmetric matrix, its logarithm is diagonal in an eigenbasis.
If the matrix is positive definite, the exponential of \(t\) times
its logarithm has entries \(\lambda_i^t\) in that basis.

The theorem `exists_log_extension` gives a smooth function on a
neighborhood of any positive definite matrix that agrees with the
logarithm on the positive definite matrices in that neighborhood.
For \(\|1-M\|<1\), the logarithm is the sum of the series with coefficient
\(-1/n\) at \((1-M)^n\) for \(n>0\) and constant coefficient zero.
The norm bound gives radius of convergence at least one, and equality
with the logarithm follows by applying the scalar logarithm series in
the eigenbasis. At any positive definite \(M\), the scale
\(c=(1+\|M\|)^{-1}\) places \(1-cM\) in the unit ball. The same scale works
on a neighborhood of \(M\). Subtracting \((\log c)1\) from the series at
\(1-cN\) gives the claimed extension at \(M\).

The diagonal and power formulas specialize the spectral theorem. The
local extension derives smoothness from the scalar Taylor series
`Real.hasSum_pow_div_log_of_abs_lt_one` and the rescaling identity
`CFC.log_smul'`. This supplies the logarithm regularity used in the
Cartan decomposition of Wallach, *Real Reductive Groups I*
(Academic Press, 1988), Lemma 2.1.5 and Theorem 2.1.8(1).
