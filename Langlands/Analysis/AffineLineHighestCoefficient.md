# The highest coefficient of a polynomial on an affine line

`AffineLineHighestCoefficientStatement` substitutes affine linear polynomials
into a multivariable polynomial. The resulting univariate degree is bounded
by the original total degree. At a degree bounding that total degree, the
coefficient depends only on the linear terms of the substitution.

The proof expands the original polynomial by monomials. Each monomial
gives a product whose degree is bounded by the monomial degree. A monomial
of lower degree contributes zero. At its degree bound, the coefficient is
the product of the coefficients at the bounds of the factors, and those
come from the linear terms.

This elementary polynomial identity governs the top degree of the ray
polynomials under translation of their affine base.
