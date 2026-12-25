# Computing quadratic transfer on the chosen Weil element

The theorem `unitaryArtinTransfer` proves `UnitaryArtinTransferStatement`. It rests on a general lemma, `UnitaryBlocks.transfer_of_index_two`, which computes transfer for an arbitrary homomorphism from a subgroup $H$ of index two to a commutative group. Take coset representatives $1$ and $s^{-1}$ for $s$ outside $H$. They represent distinct cosets, which exhaust the quotient by its cardinality. The proof expands `MonoidHom.transfer_def` using this transversal.

If $x$ lies in $H$, both cosets are fixed. The two terms come from $x$ and $sxs^{-1}$. Otherwise the cosets are exchanged. In the order used by the expansion, the terms come from $xs^{-1}$ and $sx$, whose product is $x^2$. The homomorphism property combines the two values in each case.

Apply this calculation to the projection onto the topological abelianization of the nested Weil subgroup. Its index is the field degree. The transfer relation of the given normalized family, evaluated on the projection of $x$, identifies the reciprocity value after transfer with the inclusion of the original unit. The latter is $-1$. The identification `nestedWeilEquiv` carries the two formulas to the Weil group of the intermediate field.

For the last assertion compose the map of abelianizations induced by `intermediateWeilOf`, the intermediate component of the given family, and the induced map on units of the field isomorphism. On the specified inverse images the Weil maps cancel, and the field isomorphism preserves $-1$.
