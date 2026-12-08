# Lower-degree cancellation at unitary collision points

`unitaryWeightedBlockCollisionDerivative` evaluates the derivative in
all collision root directions at zero after multiplying a block-coordinate
polynomial by a smooth function. This evaluation is real-linear in
the polynomial.

If the multiplier is invariant under the permutations that preserve the
reference circle entries, the evaluation changes sign after transposing
two coordinates in one block. The transposition induces one original
Weyl transposition, and the collision derivative transforms by its sign.
The alternating-functional degree bound then gives zero on every
polynomial whose total degree is below the sum of the triangular
block degrees. Renaming variables gives
`collisionDerivative_mul_polynomial_eq_zero_of_totalDegree_lt`
in the original angle coordinates, with the same degree bound.
