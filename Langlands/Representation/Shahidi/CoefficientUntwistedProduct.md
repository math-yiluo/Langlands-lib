# Local coefficients for an untwisted normalized product

`zeroTwistedTwoBlockProductEquiv` uses the identity equivalences of the two actions at exponent zero and induces them to the two-block normalized product.

`IsLeviRectangularLocalCoefficient.congr_equiv` transports the coefficient between equivalent generic pairs using existence and the pullback along the inverse equivalences. Applying it to the zero-twist product allows specialization of `firstPastPairCoefficient_multiplication` to two exponents zero. With the two spectral rescalings equal to the identity, the coefficient is the ordinary product of the two pair coefficients.
