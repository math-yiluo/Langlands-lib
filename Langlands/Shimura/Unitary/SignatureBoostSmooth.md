# Smooth rectangular coordinates in split signature

The rectangular matrix \(B\) parametrizes the Hermitian representative
`signatureBoostMatrix B` of the split signature group modulo the two block
unitary groups. Its lower-right block is \(D=(1+B^*B)^{1/2}\) and its upper-left
block is \(1+B(1+D)^{-1}B^*\). The positivity of \(1+B^*B\) lets Lean apply the
local smooth square root from `Langlands.Analysis.PositiveMatrixSquareRoot`.
Inversion is smooth at the unit \(1+D\). These facts give
`contDiff_signatureBoostMatrix` on the entire rectangular matrix space.

For an ambient matrix with upper-right block \(b\) and invertible lower-right
block \(d\), `signatureFrameUnitary d` is \(v=(dd^*)^{-1/2}d\) and
`signatureBoostCoordinate` is \(b v^*\). The matrix \(dd^*\) is positive
definite at such a point. The same square root and inverse results give
`contDiffAt_signatureFrameUnitary` and `contDiffAt_signatureBoostCoordinate`.
Smoothness here is over \(\mathbb R\) because conjugate transpose is real-linear.
The proofs assemble the blocks using real continuous linear maps and use
bounded real bilinearity of matrix multiplication.
