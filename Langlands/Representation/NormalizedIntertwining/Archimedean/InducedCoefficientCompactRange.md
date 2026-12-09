# The finite-dimensional range of a compact test of a coefficient transfer

`TransferData.exists_finiteDimensional_compactTest_range` controls the range
of a weighted compact test of Levi slices of a coefficient transfer. Each
block map is an injective smooth realization of a compact-finite admissible
block module that respects compact translations and right derivatives.
For a fixed finite-translation weight, finite compact interpolation in
that realization gives a fixed finite span of block image functions
containing the weighted averages of all right translates.

The slice formula `TransferData.transfer_slice_eq` expresses a transferred
slice as a scalar times a right translate of a product-span function in the
block images. Product integration puts the weighted average of that
translate in the Levi span of the fixed finite block spaces. This range
works for every section and every slice base point.
