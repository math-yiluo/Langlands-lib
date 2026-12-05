# Scalar measures on block radical coordinates

The measure `radicalEntryMeasure` uses one copy of a scalar measure \(\mu\) for
each entry of every strictly upper block, transported through the radical
coordinate equivalence. The number of scalar coordinates is
`radicalEntryDimension`, given by \(\sum_{i<j} n_i n_j\) for block sizes \(n_i\).
The identity
\[
2\sum_{i<j} n_i n_j+\sum_i n_i^2=N^2
\]
shows that `radicalEntryDimension_permute` holds for any reordering of the blocks.
The proof partitions the ordered pairs of blocks into those above, below, and
on the diagonal. Swapping the two indices identifies the upper and lower sums.

For a sigma-finite additive Haar measure on a locally compact second countable
commutative topological ring, with Borel measurable structures on the ring and
the radical, `measurePreserving_radicalEntryPattern_mul` sends the product of the
scalar measures on two complementary patterns to `radicalEntryMeasure`.
The Boolean parameter selects the multiplication order. The proof groups the
entries of each pattern into rectangular blocks and applies the block shear
theorem to the resulting product measures.

For a measurable subring \(O\) and a sigma-finite scalar measure,
`radicalEntryMeasure_integralSubgroup` computes the mass of radical elements in
the integral subgroup as \(\mu(O)^{\sum_{i<j}n_i n_j}\).
It uses the integral-subgroup criterion in radical coordinates and evaluates
each block rectangle by the product measure formula over rows and columns.

## Provenance

The construction and proofs use the grouping equivalence in
`Langlands.Group.GL.BlockRadicalEntryMeasure`, the complementary block
multiplication theorem in `Langlands.Group.GL.BlockRadicalShear`, and the block
mass formula in `Langlands.Group.GL.BlockUnipotentProductMeasure`.
