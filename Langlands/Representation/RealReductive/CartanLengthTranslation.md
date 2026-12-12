# Product estimates and compact sublevels for Cartan length

`exists_cartanLength_mul_le` in [CartanLengthProduct](CartanLengthProduct.md) bounds the Cartan length of a product by a
fixed positive multiple of the sum of the lengths of its factors. In the
regular matrix representation, the compact polar factor acts unitarily.
The norm of the self-adjoint polar logarithm is controlled by the norms
of both signed matrix exponentials. Submultiplicativity bounds the norms
of the matrix of the product and of its inverse, and comparison of the
finite-dimensional norms transfers the estimate to Cartan length.

`isCompact_cartanLength_sublevel` uses the coercive bound for Cartan length
on the polar Lie algebra. A sublevel is closed by continuity and lies
in the continuous image of the product of the maximal compact subgroup
with a closed ball of polar logarithms. These estimates follow from the
polar decomposition and matrix norm comparison in `CartanLengthConjugation`.
