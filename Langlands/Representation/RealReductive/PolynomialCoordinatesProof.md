# Polynomial coordinate calculus

For `polynomialCoordinates`, expand the first input of the real bilinear map in a finite basis. After applying a functional, every term is a basis coordinate of the first input times a linear functional on the second. Closure of `polynomialFunctions` under products and sums proves the claim.

The companion lemmas for `HasPolynomialCoordinates` use the generators of the polynomial algebra for substitution and linear maps. Products of spaces are handled by the two inclusions, and finite families by summing single-coordinate inclusions. Algebra multiplication is bilinear and powers follow by induction. In finite-dimensional normed spaces `contDiffAt` expands the output in a basis and applies `analyticOnNhd_comp_of_mem_polynomialFunctions` to each coordinate along the identity.
