# Cancellation of polynomial operator numerators on the active slice

`sliceUnitaryPoint` gives the character whose uniformizer value is a
specified point on the unit circle. Each such character comes from a
parameter with zero real part.

`exists_sliceOperatorQuotient` starts with a regular denominator that has
some nonzero value and a polynomial family of linear operators. For
each input vector and scalar linear test, it assumes a norm bound on a
dense subset of the unit circle by a constant times the norm of the
denominator. The constant may depend on the input vector and the test.

Multiplying a regular scalar function by a power of the uniformizer
coordinate gives an ordinary polynomial and preserves its norm on the
unit circle. The proof does this for the denominator and each scalar
test of the numerator. The dense-set inequality extends to the circle.
The product of the denominator's unit-circle root factors then divides
every scalar numerator, by `unitCircleRootFactor_spec`. Undoing the
coordinate powers gives a common regular factor of the denominator and
of each tested numerator on the character space.

`exists_polynomial_operator_quotient_of_linear_tests` lifts these
divisions to a polynomial family of linear operators. The factor has
dense nonvanishing locus on the complex character space. The remaining
denominator consists of the ordinary cofactor times an invertible
coordinate power, so it has no zeros on the unit circle.
