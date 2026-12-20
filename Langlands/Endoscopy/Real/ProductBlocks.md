# Determinants and invariant forms for unequal blocks

The rows in `ProductGlobalization.Presents` can have different dimensions.
`Blocks.matrix` forms a block diagonal matrix from a finite family of
square matrices and enumerates the disjoint union of their coordinates by
one finite ordinal. Both indices use the same enumeration. The following
linear algebra is derived from the matrix description of parity in
`Parameter.ConjugateDuality` and the definition of the direct sum in
`ProductCMImage`.

For entries in a commutative ring, `Blocks.det` gives the product of the
block determinants before enumeration. First take just one block different
from the identity. The equivalence `Blocks.first` places that block first,
leaving the identity on the complement. The two-block triangular determinant
formula computes its determinant. Induction on a finite set of selected
blocks gives the result, since adding a block multiplies the partial matrix
by a matrix of the preceding kind. Simultaneous reindexing preserves this
answer, giving `Blocks.matrix_det`.

`Blocks.matrix_mul`, `Blocks.matrix_transpose` and `Blocks.matrix_smul`
express the three operations in the parity equations block by block.
Given representations of the same group, a fixed conjugation datum and
one sign, `Blocks.parity` proves that a representation given in these
coordinates has the same parity as the summands. By `Parameter.parityMatrix`
choose invertible Gram matrices on the summands. Their direct sum has
nonzero determinant by the product formula, and the two parity equations
follow by the three operations above. The sign assumption is explicit so
that the argument includes an empty index type.
