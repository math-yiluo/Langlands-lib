# Polynomial dependence of affine-line coefficients

`AffineLineCoefficientPolynomialStatement` considers a multivariable polynomial
restricted to an affine line. The line's direction is fixed and its base has
coordinates of degree at most one in a second set of variables. Each coefficient
in the line parameter is a polynomial in those variables, with total degree at
most that of the original polynomial.

The proof uses Lagrange interpolation in the line parameter at consecutive
integer nodes. Substitution at each node replaces the original variables by
affine polynomials and therefore preserves the total degree bound. Extracting a
coefficient of the Lagrange interpolant gives a fixed linear combination of
these substituted polynomials. This is the polynomial step in regrouping the
expansion in Langlands, *On the classification of irreducible representations
of real algebraic groups*, §4, equation (4.3).
