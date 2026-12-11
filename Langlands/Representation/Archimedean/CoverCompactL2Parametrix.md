# A parametrix for compact left derivatives in Haar square norm

`RealReductiveGroup.IsCoverCompactL2LeftDerivativeFamily` describes a word-indexed
family in the Haar \(L^2\) space on the lifted maximal compact subgroup.
Prepending a compact Lie algebra element to a word gives the derivative of
that word's vector under the left translation \(f(k) \mapsto f(\exp(tX)k)\).

`RealReductiveGroup.exists_coverCompactL2Parametrix` expresses every term in
such a family as the \(L^2\) image of a continuous function. The continuous
function is a finite sum of bounded linear operators applied to higher word
derivatives. The operators and the additional words are independent of the
family and of the word being recovered.

The proof uses the one-parameter integral expansion in the ordered product
coordinates of a compact Lie algebra basis. The kernels are supported in a
closed ball whose Lebesgue measure pushes forward to a measure dominated by
compact Haar measure. This domination gives bounded operators from \(L^2\) to
continuous functions by `exists_compactLeftKernelL2`. On continuous inputs
these operators agree in \(L^2\) with the integrals of the left regular action,
and density extends the agreement to all \(L^2\) inputs.
