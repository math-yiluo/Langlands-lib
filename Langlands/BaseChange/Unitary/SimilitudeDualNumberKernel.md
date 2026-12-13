# The dual-number kernel in similitude coordinates

A point in the reduction kernel has algebra coordinate \(1+\epsilon X\)
and multiplier \(1+\epsilon c\). The similitude equation becomes
\(X+\sigma(X)=c\), the defining equation of `similitudeLieAlgebra`.
Conversely this equation constructs a kernel point with inverses
\(1-\epsilon X\) and \(1-\epsilon c\). The multiplier coefficient is unique
when the scalar map into the algebra is injective. Multiplication in the
kernel adds the first-order coefficients.

The comparison uses `SimilitudeDualNumberTensor` to read the first-order
coordinates of the scalar-extended algebra and `AlgebraInvolution.Points`
for the group law and reduction map.
