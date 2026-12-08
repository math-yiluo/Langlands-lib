# Differentiating a bounded product intertwiner

`HarrisMatrixProductFiniteIntertwinerStatement` compares a Harris matrix
representation with a product action on a finite Hilbert direct sum of
copies of the distinguished representation. It assumes a bounded linear
equivalence intertwining the group actions and a Lie homomorphism
differentiating the compact-complement matrix entries along the projected
real-form exponential curves.

The proof uses the coordinate formula in `HarrisKottwitzMatrixProductHilbert`
and the finite-vector equivalence and product Lie action in
`HarrisKottwitzMatrixProductLie`. The product rule identifies the derivative
with the sum of the distinguished Lie action in each coordinate and the
matrix of derivatives acting on the tuple. The bounded equivalence preserves
compact-finiteness in both directions. Uniqueness of the derivative then
gives Lie equivariance on the real form, whose complex span is the entire
matrix Lie algebra. The resulting equivalence gives the displayed formula
for every complex Lie algebra element.
