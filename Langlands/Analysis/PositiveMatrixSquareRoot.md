# Local smooth extensions of the positive matrix square root

`matrixSquareDerivative S` is the complex-linear map
\(X\mapsto SX+XS\). The derivative rule for a product identifies
it as the Fréchet derivative of squaring at \(S\).
When \(S\) is positive definite, unitary diagonalization conjugates
this map to entrywise multiplication by \(\lambda_i+\lambda_j\).
Lean uses the positivity of every eigenvalue to show that its kernel
is zero, then obtains an equivalence by finite dimensionality.

`exists_contDiffAt_matrixSqrt_extension` applies the inverse function
theorem at \(S=\sqrt A\) for positive definite \(A\). The continuous
functional calculus gives continuity of the square root on the
nonnegative cone. Near \(A\) in that cone, its values therefore lie
in the neighborhood where the smooth local inverse of squaring
recovers them. Restriction of scalars gives real smoothness within
the cone in `contDiffWithinAt_matrixSqrt`.
