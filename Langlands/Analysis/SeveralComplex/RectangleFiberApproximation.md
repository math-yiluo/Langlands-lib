# Holomorphic approximation in the coordinate of a rectangular cut

Suppose a function is analytic on a neighborhood of the product of an open
parameter set and a closed rectangle. On the product of a compact parameter
subset and a compact subset of the rectangle's interior,
`exists_analytic_approximation_on_rectangle` approximates the function uniformly
by functions analytic for all values of the rectangular coordinate.

For each oriented edge, the proof chooses a center far enough into the
half-plane containing the compact subset. The squared distance to this center
is then strictly smaller on the compact subset than at any point of the edge.
Compactness bounds the ratio of these distances by a constant strictly less
than one. The finite geometric expansion of the edge's Cauchy kernel gives an
integral with polynomial dependence on the rectangular coordinate and analytic
dependence on the parameters. The remainder is the original integrand times
the corresponding power of the ratio. Its integral tends uniformly to zero
because the original integrand is bounded on the compact product. Combining
the four approximations by the rectangular Cauchy formula proves the result.

This approximation provides the extensions in the cut coordinate used to patch
finite sets of generators across a face. [Cartan, exposé 19, §2](https://numdam.org/item/SHC_1951-1952__4__A19_0/)
