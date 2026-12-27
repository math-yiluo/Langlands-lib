# Full products in the ordinary counts

`PeelBlocks.originalBlock` multiplies the retained Lie block, with its class character, by the auxiliary original block. `InducedBlocks.wholeBlock` multiplies the two blocks of an induced row. Both use the multiplication of [Levi blocks](LeviBlock.md), so all Levi values are defined by face integrals of the product.

`original_whole` identifies the value at each Levi with the original integral over the full set of places. `InducedBlockFamily.values_whole` identifies the ordinary integral at any admitted subsystem with the top value of that row's product. The first identification evaluates the assembly of a place partition at the union. The second also uses uniqueness of the admitting Levi to identify the selected row.

`PeelBlocks.MeasurableProducts` requires measurable densities and chamber differences on these products. `LocalFactor.measurableProducts` proves it for a normalized local family and any list of [auxiliary factors](DecomposedMeasurability.md). Each product combines the measurable differences in a local Lie family with those on its auxiliary block. For an induced row, the retained family is the specified induced family at the top Levi and the family of the lower model at a proper Levi. Both cases use the trivial character at the retained place.
