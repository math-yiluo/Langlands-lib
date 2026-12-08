# Induction of complex standard list models

Each complex standard block is a principal series of a list of characters. `complexTwistedFlatten` gives the list obtained by twisting each character by the spectral parameter of its parent block and concatenating in matrix coordinate order. The Borel character at each diagonal position is the corresponding block character times the coarse determinant character. The identity Levi transfer and the block restriction in the opposite direction give equality of the K-finite induced functions with those of the concatenated principal series.

`complexStandard_refinementCarrierEqualities` applies the comparison to the coarse and refined shapes at zero inner twists. Refinement replaces each list by its individual character entries. Permuting coarse blocks preserves the order of the entries inside them, so the two models use the same concatenated list on the source and on the target.
