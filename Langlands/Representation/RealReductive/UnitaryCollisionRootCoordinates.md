# Root directions of the unitary collision blocks

`unitaryCollisionBlockRootEquiv` uses the increasing enumeration of each
eigenvalue fiber to identify its ordered pairs with the positive roots
of the original diagonal that collide there. This yields
`collisionRoots_card_eq_blockVandermondeDegree`, which sums the triangular
degrees of the individual blocks. Reindexing the product by the same
equivalence gives the equality of the block and collision linear
Vandermondes. It also carries each original root direction to the
direction between its two block coordinates. For a function smooth at
the reindexed evaluation point, the chain rule transports the derivative
by the linear angle equivalence. Symmetry of the iterated derivative
identifies the two enumerations of the same root directions.

`collisionDerivative_comp_preserving_spectrum` applies to a globally smooth
function at zero in the translated angles. Pullback by a permutation
preserving each reference circle entry multiplies its collision derivative
by the full Weyl sign. The permutation preserves the collision root set. In
translated angles the group Vandermonde transforms by the full Weyl
sign, since each permuted reference circle entry is the original entry.
Its reference derivative is nonzero. Comparing the transformation
rules for this derivative identifies the orientation factor of the
collision derivative with the Weyl sign.
