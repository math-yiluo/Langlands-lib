# Extending Harris Harish-Chandra modules from norm one

Section 1 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (1992), printed pp. 654–655, gives the
similitude equation, the centralizer and the real signature unitary
product for the multiplier kernel. In the Harris signature chart in
positive rank, a stabilizer element factors as a positive scalar and an
element of the norm-one stabilizer. The scalar is the positive square
root of the multiplier. The Lie projection subtracts half the
infinitesimal multiplier times the diagonal identity.

`HarrisNormOneGKExtensionStatement` extends a norm-one Harish-Chandra
module with a given continuous character of the positive scalars. The
Lie action of the diagonal identity is specified by the derivative
of that character along the real exponential at zero.

The proof bounds the extended orbit span by the norm-one orbit span.
Continuity follows from the continuity of the scalar and norm-one
coordinates. The actual tangent projects to a norm-one tangent by
`harrisNormOneTangentProjection`. Taking the logarithm of its positive
scalar coordinate and composing with the character of the exponential
gives the scalar term in the derivative. The norm-one projection
intertwines the adjoint actions, and the infinitesimal multiplier is
adjoint-invariant, which gives covariance.
