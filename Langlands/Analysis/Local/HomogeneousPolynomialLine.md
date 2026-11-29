# Leading term of a homogeneous polynomial along affine lines

Over an infinite field, a nonzero homogeneous polynomial \(P\) of
degree \(d\) is nonzero at some vector \(v\). For every vector \(x\),
`homogeneousPolynomialLine` represents \(P(x+tv)\) as a polynomial
in \(t\) with degree \(d\) and leading coefficient \(P(v)\).

The substitution sends each variable to its affine polynomial in
\(t\). In every monomial of total degree \(d\), the coefficient of
\(t^d\) comes from the degree-one coefficients of the affine factors.
Thus the top coefficient of the substitution is independent of \(x\)
and equals \(P(v)\). The nonzero value forces equality in the degree
bound.

This supplies affine lines with uniform leading coefficient for
negative-power integrals of homogeneous polynomials. The Cartan
discriminant estimate in Harish-Chandra, *Harmonic Analysis on Reductive
p-adic Groups* (1970), Part VII, Lemma 44, printed p. 89, motivates
this use of the line restrictions.
