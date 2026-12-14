# Equations on a polynomial envelope

This module derives three tests from the defining vanishing condition in
`PolynomialEnvelope`. Linear equations pass to the polynomial envelope after
composition with a linear functional. A relation saying that the product of
two linear coordinates is one passes to it by `bilin_diag_mem_polynomialFunctions`
applied to the bilinear pairing obtained from multiplication and a linear
functional. In both tests the dual separates points.

For the condition `u X u⁻¹ ∈ V`, test against every linear functional vanishing
on `V`. Multiplying by the nonzero determinant of left multiplication by `u`
replaces the inverse with the polynomial numerator in `WeylDiscriminantPolynomial`.
The resulting polynomial vanishes throughout the envelope. Cancelling the
determinant and using the annihilator criterion for membership gives the
conjugation test.
