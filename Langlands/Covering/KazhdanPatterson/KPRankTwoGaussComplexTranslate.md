# The torus translate in the complex rank-two Jacquet integral

`kpRankTwoGaussComplexJacquetIntegral` uses the scalar upper-root coordinate
on the complex unipotent group. The unique inversion root of the reversing
permutation in rank two identifies this coordinate with the coordinates of
`KPComplexOpenCell.phaseJacquetIntegral`. Transport of the Haar measure along
this identification gives a smooth flat family whose scalar-coordinate
Jacquet integral is entire and nonzero at a prescribed inducing parameter.
Each section of the family is nonzero by uniqueness of flat extension.

`kpRankTwoGaussComplexJacquetIntegral_translate` evaluates the local integral
with a diagonal factor \(d\) on the left and \(\operatorname{diag}(a,1)\) on
the right. In the integrand substitute \(x=ay\). Then
\(n(ay)\operatorname{diag}(a,1)=\operatorname{diag}(a,1)n(y)\), and moving the
diagonal factor through \(w_0\) exchanges its entries. The principal-series
law supplies the weights at \(d\) and \(\operatorname{diag}(1,a)\).
The scalar change of variables contributes the Haar Jacobian \(\lVert a\rVert^2\).
The remaining integral has the phase \(y\mapsto\psi(ay)\) and no torus
translate. This is the complex-place change of variables used with the
Gauss sum comparison of Kazhdan and Patterson, *Metaplectic forms*,
§II.3, pp. 130 and 134.
