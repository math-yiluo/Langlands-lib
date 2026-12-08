# Matrix blocks of a diagonal unitary centralizer

The coordinates of a diagonal matrix partition into the fibers of its diagonal
entries. `unitaryClusterCoordinates` enumerates each fiber in increasing order and
identifies the resulting disjoint union with the original coordinate set. The positive
coordinates of each fiber form an initial segment, whose size is
`unitaryClusterSignature`. The proof identifies this segment as the indices before
the first negative coordinate, or as the full fiber when every coordinate is positive.

`unitaryBlockEmbedding` places a family of square matrices in these blocks.
`unitaryMatrixBlocks` reads the blocks. The entrywise equation for commuting with a
diagonal matrix forces every entry between distinct fibers to vanish. Consequently
block extraction and embedding are inverse on the commutant. Both maps are continuous
in the matrix entries.

`signatureAdjoint_unitaryBlockEmbedding` uses the initial-segment description to
identify the restricted signature adjoint with the standard signature adjoint of each
block. `trace_unitaryBlockEmbedding` identifies the trace with the sum of the block
traces. Applied to products of two embedded block matrices, this identifies the real
trace pairing used for the centralizer measures.
