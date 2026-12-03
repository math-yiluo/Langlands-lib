# Covariance and uniqueness of the Harris differential

`harrisDifferentialCovariance` proves `HarrisDifferentialCovarianceStatement`.
The signature adjoint commutes with conjugation by a similitude, so the real
form is stable under its adjoint action. Matrix exponentiation commutes with
matrix conjugation, and the multiplier coordinate is fixed. These identities
show that the exponential curve of an adjoint-transformed tangent is the
conjugate of the original exponential curve.

Apply the given differential to one curve with the functional composed with
`τ(g)` and to the other with the vector transformed by `τ(g)`. The two scalar
functions agree by the conjugation identity. Uniqueness of their derivatives
and separation by the algebraic dual give the covariance formula on real-form
tangents. Complex linearity extends the formula to all of the Harris Lie
algebra using `harrisRealForm_span`. This gives the covariance of Knapp–Vogan
(1995), (1.86)(iii), for the matrix model.

`isHarrisDifferential_unique` uses the same spanning argument with the same
curve for both Lie actions to show that the tangent condition determines the
complex differential.
