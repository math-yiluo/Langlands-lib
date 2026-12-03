# Reversal of uniform covered Levi blocks on determinant powers

For a block shape with equal block sizes, reversing the blocks
preserves the shape. Conjugation by the block reversal matrix
sends a block diagonal tuple to its reverse, retaining the
coordinates inside each block. Its lift normalizes the covered
Levi.

Consider two homomorphisms from the cover of a single block
to the ambient cover. The first includes a block and conjugates
by the lifted reversal. The second includes the reversed block.
The preceding computation makes their projections equal.
Both preserve the coefficient inclusion, on which conjugation
is trivial. Their coefficient ratio is multiplicative because
the same ambient cocycle factor occurs in both products. The
ratio is one on coefficients and therefore factors through a
character of the linear block. The published blockwise
determinant-power character lemma makes this character trivial
on the determinant-power subgroup. The homomorphisms agree
there in the cover.

The product comparison is multiplicative and its restriction
to a single factor is the individual block inclusion. The
single-factor identities therefore give the conjugation
formula for the entire determinant-power product. This is the
group calculation for reversing determinant-power tensors of
the Kazhdan–Patterson blocks. It uses the block comparison in
`CoveredLeviIndividualBlock` and the cochain independence
argument of `BlockPowerComparison`.
