# Degree bounds modulo the Cartan characteristic ideal

The top bounded monomial `unitaryCartanTopSymbol` has exponent \(n-1-a\)
in each coordinate \(x_{i,a}\). This exponent counts the later
coordinates in the block. The degree of the top monomial is therefore
the Vandermonde degree `unitaryLieCollisionDegree`.

The triangular relations reduce every homogeneous monomial modulo
`unitaryCartanCharacteristicIdeal` to a linear combination of
monomials of the same degree with all exponents bounded by these top
exponents. The proof uses strong induction on coordinate weight. If
a power exceeds the bound, the corresponding relation replaces that
power by terms of the same degree and strictly smaller weight.

No bounded monomial has degree greater than the Vandermonde degree.
At that degree, equality of total degrees forces equality of every
exponent with its bound. Consequently every homogeneous symbol of
higher degree belongs to the ideal, and every symbol homogeneous of
the Vandermonde degree agrees modulo the ideal with some scalar
multiple of `unitaryCartanTopSymbol`.
