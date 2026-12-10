# Right invariance of product factors

`ProductRightInvariantFactorsStatement` says that a right-invariant left Haar
product on locally compact groups has right-invariant factors. The factors
are s-finite and carry their Borel measurable structures. The second group is
second countable.

In the proof, inversion of the product is the product of the inverted
measures by Mathlib's `Measure.map_prod_map`. Inversion turns right
invariance into left invariance and preserves positivity on open sets and
finiteness on compact sets. Applying `haarProductFactors` thus gives left
invariance of the inverted factors. A second inversion gives the desired
right invariance.
