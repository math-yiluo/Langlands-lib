# Projecting tangents of the Harris stabilizer to norm one

Section 1 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (1992) gives the similitude equation, the
multiplier and the centralizer \(K_\infty\) on printed p. 654. It
identifies the real multiplier kernel with a product of signature unitary
groups on printed p. 655. The Harris signature chart has a matrix
coordinate and a similitude multiplier. In positive rank,
`isTangent_harrisChartEquiv` transports actual stabilizer tangents to
tangents in this chart.

The proof applies the actual tangent tests to the real and imaginary
parts of every matrix entry. At the distinguished place, the resulting
matrix derivative gives the derivative of the product of the matrix
and its signature adjoint. The similitude relation identifies each
diagonal entry of that product with the multiplier. At the identity the
infinitesimal similitude relation identifies its derivative with the
multiplier coordinate of the Lie algebra chart.

`HarrisNormOneTangentProjectionStatement` applies the matrix
normalization to an actual stabilizer tangent. The resulting curve is
tangent to the norm-one stabilizer with the projected Lie element.
The derivative of the positive square root of the multiplier is
half the real multiplier coordinate. The proof uses
`harrisUnitaryTangent_projection` and `harrisRoot_hasDerivAt` after
transporting the tangent to the chart.
