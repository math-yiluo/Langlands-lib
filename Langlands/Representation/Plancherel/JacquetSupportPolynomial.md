# Polynomial descent into the first Jacquet support step

`JacquetFirstSupportPolynomialStatement` concerns the native ordinary Jacquet
quotient of full smooth induction, with a chosen scalar normalization of the
output Levi action. For an ordered double-coset filtration, assume a polynomial
in a fixed Levi element annihilates each graded quotient after the first.
The product of these polynomials sends any Jacquet class to one represented by
a section supported in the first orbit.

The proof transports each polynomial through the graded projection. Its
vanishing puts the result in the preceding step. The finite filtration
product from `PolynomialIsolation` composes these lowering operations,
and membership in the native first support step supplies the section.
This proof works over a commutative coefficient ring.
