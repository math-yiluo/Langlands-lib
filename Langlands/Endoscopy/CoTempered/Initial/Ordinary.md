# The ordinary parameter on the inducing row

`InitialOrdinaryRow.shape` derives the standard shape used in the comparison of factors in AGIKMS §7.3, pp. 126–127. Its inputs include the label and trace identifications of `InitialOrdinaryRow`. The proof uses `c.mark.ordinary.decomposes` on the actual parameter of the inducing representation.

The tempered part is a sum over the presented blocks of the ordinary row. The row identification and the block trace hypotheses express this sum with the labels of the Jacquet table. On a segment, the matrix formula for the ordinary parameter gives its trace by summation over both tensor indices. The attachment to the inducing blocks identifies the Weil trace. The reflected segment has the opposite twist by `reflectedTerm` and `blockDual`. The multiset equality for the inducing segments therefore gives the full character identity with `standardTwists`.

The tempered labels have positive lengths by hypothesis, and the segments have positive length by construction. Applying `shapeOfTrace` now gives the matrix presentation. `initialOrdinaryCheck` uses this presentation in `initialAssemblyCheck` for the two types of the marked GL block.
