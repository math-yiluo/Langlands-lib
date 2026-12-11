# Absolute integrability from Cartan orbital bounds

The normalized absolute Cartan orbital integral is the integral of the
norm of a function along a Cartan orbit, multiplied by the square root of
the absolute Weyl discriminant. The normalization is the one in
Harish-Chandra (1966), *Discrete series for semisimple Lie groups II*,
Theorem 5, printed p. 32.

The comparison assumes that the orbit integrals converge absolutely on
the regular Cartan and that the product of the function and class
function is almost everywhere strongly measurable. For a class function
on the regular set, an integrable majorant on the Cartan of its
discriminant-normalized norm times the normalized absolute orbital
integral suffices for integrability on the regular conjugates of the
Cartan.

The proof uses the Weyl pushforward of the product of the quotient
measure with the discriminant-weighted Cartan measure. At a regular
Cartan point the invariant factor is constant in the quotient variable.
The majorant gives integrability of the integral of the norm in that
variable, and the Weyl pushforward transfers product integrability to
the regular conjugates. This implements the absolute integrability step
in the Weyl comparison of Harish-Chandra (1966), Theorem 7 and its
Corollary, printed pp. 38–39.

The power-decay corollary uses one plus the Cartan length as the weight.
Its exponent in the product is the character growth exponent minus the
orbital decay exponent. When the decay exponent exceeds the growth
exponent by more than the dimension of the split Cartan factor,
`integrable_cartanLength_rpow` supplies the integrable majorant.
