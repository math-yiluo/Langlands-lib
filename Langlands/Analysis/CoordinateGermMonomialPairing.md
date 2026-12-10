# Differential pairing of coordinate polynomials

For complex polynomials \(P,Q\) on finitely many real coordinates,
`coordinateGermPolynomialPairing P Q` evaluates \(P(\partial)Q\) at zero.
Its value on \(X^a,X^b\) is zero for distinct exponents. For \(a=b\) it
is \(\prod_j a_j!\).

Coordinate differentiation of the polynomial germ agrees with formal
partial differentiation. Moving one variable from the first monomial to
a derivative on the second lowers its exponent in that coordinate and
supplies the corresponding integer factor. Induction on the first
monomial gives the factorial formula.
