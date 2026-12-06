# Matrices for simultaneous segment reversal

In the simultaneous reversal used in Mœglin and Waldspurger, §I.8, the
coordinate permutation fixes each segment block setwise. Its restriction to
that block is the coordinate permutation for the reversal of its fine blocks.
The proof uses the flattening formula for block indices and the action of
`blockPermutation` on each block index.

The Tits exponent at a coordinate counts the inversions in its segment whose
smaller index is that coordinate. The matrix entries therefore identify the
ambient Tits representative with the Levi embedding of the local
representatives. The scalar coordinates of the upper inversion radical are
reindexed by `segmentInversionCoordinatesEquiv`. An inversion root stays
inside one segment and the remaining entries agree with the block diagonal
matrix. Conjugating this equality by the Tits representatives gives the
corresponding identity for the source radical translates.
