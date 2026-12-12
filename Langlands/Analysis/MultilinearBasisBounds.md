# Multilinear estimates from basis evaluations

`multilinear_apply_le_of_basis_apply_le` bounds a multilinear map on tuples
from a finite-dimensional real normed space. If the norm of every
basis-tuple evaluation is at most \(M\), the bound on an arbitrary tuple is
\(KM\) times the product of the norms of its entries. The nonnegative
constant \(K\) depends on the basis and the number of arguments.

The proof expands each argument in basis coordinates, then applies
multilinearity and the triangle inequality. The sum of the operator norms
of the coordinate functionals bounds the sum of absolute coordinates of
each argument. `multilinear_norm_le_of_basis_apply_le` applies the resulting
pointwise estimate to the operator norm of a continuous multilinear map.
