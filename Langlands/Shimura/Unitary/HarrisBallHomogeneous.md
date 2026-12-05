# Homogeneous spaces of weighted ball polynomials

`ballPolynomialToLp` sends a scalar polynomial and a constant vector to the
corresponding weighted vector in the invariant \(L^2\) space. This map is
complex linear in each argument. The subspace `ballHomogeneousDegree W n`
is the sum of its ranges on the monomials of total degree \(n\), with the
constant vector varying in the coefficient space.

There are finitely many exponent vectors of any fixed total degree on the
finite coordinate set. If the coefficient space is finite-dimensional, each
monomial range is finite-dimensional, and their sum is finite-dimensional.
Expansion of a polynomial in monomials identifies the sum over all degrees
with the span of the weighted polynomial vectors. Its closure is
`ballPolynomialSpace W`. The degree-zero subspace is the range obtained from
the constant polynomial \(1\).
