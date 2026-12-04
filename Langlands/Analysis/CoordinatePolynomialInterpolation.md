# Polynomial interpolation on a product

Let \(V_i\) be infinite subsets of a field, indexed by finitely many
coordinates. Suppose \(f\) on their product agrees on each coordinate
slice with a polynomial of degree at most \(d\).
`exists_mvPolynomial_of_coordinate_polynomials` gives a multivariate
polynomial agreeing with \(f\) on the product.

The proof uses induction on the number of coordinates. In the first
coordinate choose \(d+1\) distinct interpolation nodes. Each slice
with its first coordinate fixed at a node is a polynomial by
induction. Multiply each of those polynomials by the corresponding
Lagrange basis polynomial in the first coordinate and sum.
Univariate interpolation proves equality on every first-coordinate
slice.
