# Integral closure and finite products

`integralClosurePi` proves `IntegralClosurePiStatement`. Each projection is
an algebra homomorphism, so `AlgHom.mapIntegralClosure` sends an integral
tuple to an integral component. Equality of all components detects equality
of tuples. For surjectivity, take a tuple of integral elements and choose a
monic polynomial killing each component. The product of these polynomials
is monic. After projection to any component its evaluation has a zero
factor, by `Polynomial.aeval_algHom_apply`. Thus it kills the whole tuple.
This proof works for any commutative base and finite family of commutative
algebras, including the empty family.
