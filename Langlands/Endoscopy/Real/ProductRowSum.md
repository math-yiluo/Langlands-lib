# Reassembling the standard rows

`Blocks.Assembled` expresses a local general linear representation as a
direct sum of specified row representations in one fixed enumeration.
The index type of the rows may be a subtype, such as the symplectic rows
of a given shape. This construction extends the matrix description in
`Parameter.DirectSumLStatement` to those index types.

`Blocks.restrict` checks the entry formula for an injection of row
indices. Equality of two indices is reflected by the injection, so both
the diagonal entries of blocks and the zeros between them are preserved.
Given `Parameter.DirectSumLStatement`, `Blocks.exists_assembled` numbers
the rows by a finite ordinal, applies the statement to that numbering,
and uses the entry formula to recover the prescribed coordinates.
`Blocks.Assembled.det` and `Blocks.Assembled.parity` apply the determinant
and common-sign formulas in `ProductBlocks`.

`CM.rowOrder_blocks` computes the matrix of the full sum in the order
used by `ProductCMTransfer`. On each of the two sides apply the entry
formula for subtype inclusion. The mixed entries vanish because one
index is symplectic and the other is not. This computation allows
arbitrary matrices on the individual rows. Comparing the result with
`standardMap_blocks` proves `presents_of_assembled` for the trivial
embedding character. This last assertion assumes given representations
on both sides and requires no direct-sum existence hypothesis.
