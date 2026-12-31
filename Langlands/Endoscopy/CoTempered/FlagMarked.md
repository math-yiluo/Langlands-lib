# The marked tensor identifications on the rational flags

The two squares are the reordering and quotient compatibilities in the comparison for AGIKMS, Theorem 6.5.1 (p. 114). Here the marked exponent is the vector of mixed exponents at zero. Both reordering integrals can be continued to this vector.

`IntegralDiagram.ReorderRegular` extracts a common clearing denominator for just these two arrows. `reorder_regular` obtains it from the presentations of the five regular arrows. Keeping only the two required coefficients allows a change of refined normalization on the bottom arrow.

`ReorderScales` compares the compact masses and cross products of the two scalar fractions on the ray through the marked exponent. Each denominator must be nonzero somewhere on the ray. `ReorderScales.scalar` divides only in the common initial region, using source chart transport for the translated denominator. Thus a zero in an uncancelled fraction at the mark causes no division there.

`TensorData.continued` uses the two ray chambers and the common quotient measure for the actual rational flags. The inducing coordinate changes on the vertical arrows are constant. The identification on middle sections is determined by its action on pure tensors. `tensor_continued` invokes continuation of the first square and the tensor projection formula for the second. Besides the geometric and image data this requires reflection invariance of the unramified twists on the ray, the scale and regularity tests, and the actions of the two inducing identifications on pure tensors. It does not determine those actions for a specific packet.
