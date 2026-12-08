# Trace density in the blocks of a diagonal unitary centralizer

`HasUnitaryProductBlockTraceDensity` uses the real trace pairing summed over
the blocks, and bases in the skew subspace of the block algebra. The
exponential box uses the matrices of the associated unitary group.

`hasTraceDensity_iff_unitaryProductBlockTraceDensity` compares a centralizer
measure with its pullback by the group equivalence. Mapping a basis by the
Lie algebra equivalence preserves the coordinates of the vectors in its
boxes. The exponential identity identifies the group points in those boxes,
and the trace identity identifies the Gram matrices. Reindexing a basis
preserves the box and its Gram determinant, which allows the two density
conditions to use the same basis index.
