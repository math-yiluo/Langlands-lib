# Combining the even orthogonal standard blocks

`evenChartParameter` proves `EvenChartParameterStatement`, the p-adic flag construction for the determinant calculation of AGIKMS v3, Appendix A.6, Lemma A.6.1 and §1.7. The archimedean case is separate.

A positive level forces a nonzero restriction because the level is itself in the split centre. Such an axis belongs to a chart interval and cannot be the negative axis of a turned wing. The hypothesis on dual classes therefore supplies `OppositeBlocks`.

For the weight zero, `evenBlockGeometry` gives the number of residual lines. With none, the diagonal condition follows from triangularization and the empty equivalence. Otherwise `evenResidualTorus` gives the signed diagonal and allows arbitrary extension of the torus from the residual axes. In the nonsplit case the final axis is among these, so the splitting sign contributes trivially at all nonzero restrictions.

Use the first coordinate of each chart interval to choose the oriented parameter and its opposite. The restriction is constant throughout that interval. In chart coordinates `GLBlocks.torus_of_blocks` triangularizes the chosen matrices and extends the prescribed values. Pull the torus back through the involution `Even.turn`. The interval bijection of `evenBlockGeometry` labels the diagonal, and `classicalBlockDiagonals` gives the opposite diagonal by inversion and reindexing. These forms also give `GLBlocks.Coordinates` by conjugation of an upper triangular matrix.

For a square discriminant the splitting is trivial and `padicSplitBlocks` constructs the parameter. For a nonsquare the diagram changes just the last sign, so `padicEvenBlocks` uses the signed diagonal. Both constructions keep the prescribed pairs and the same torus. Changing the extension bit leaves the split centre, restricted weights and these diagonal conditions unchanged.
