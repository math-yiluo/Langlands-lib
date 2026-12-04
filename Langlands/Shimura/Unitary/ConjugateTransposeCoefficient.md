# Smooth Hilbert coefficients under conjugate inverse transpose

`twistedCoefficientLifts` pulls back the scalar coefficients of an infinite
adelic action by conjugate inverse transpose. The transport of the enveloping
action follows from the separate pullback identities for CM conjugation and
inverse transpose. Their center-finiteness identities preserve the central
condition. Compact finite vectors for the original compact action remain
finite under restriction along the compact endomorphism. The transported
coefficient map intertwines this endomorphism with compact translation on the
smooth functions. The center and compact conditions together give the joint
finiteness used by the coefficient comparison.

`infiniteConjugateTranspose_covariance` then applies
`intertwines_infinite_of_coefficients` to the original and the transported
coefficients. The algebraic compact and differential covariance is enough
to give group covariance for the bounded extension on the Hilbert space.
