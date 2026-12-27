# Measured products for comparison of paired traces

The local factors of the comparison in Halleck-Dubé, §17, use heights on a common real space. This module constructs products realizing the ordinary tables used in `PairedPlaceComparison`. It also gives the spectral criterion for these products to yield the required equality of stable values.

## Ordinary values on the induced rows

For the trivial root induction, `InducedBlockFamily.Realizes` requires a measurable product on each admitted row. Each factor must have the prescribed ordinary value on every face of that row. `Realizes.whole` applies `InducedDatum.product_nodeAt` at the top face. Since its root set is the original node of the row, the value of the product is the convolution at that node.

Assume the local face model statement. In `StableLieFamily.realizes_positive`, the retained factor is the Levi block of the positive model at the admitted node. On the top row this uses the prescribed local family. The face model comparison in `PairedPositiveTable` identifies all its face values with the positive table. We use the hypothesis on the auxiliary table to choose a measured realization in this same model's coordinates. The product has measurable density and chamber differences by the corresponding facts for its two factors.

## Auxiliary places and the two systems

`BranchTables.measured` applies the simple evaluation calculation at the split branch, whose local group has order one, and at each exceptional branch, whose group has order prime to the characteristic by `ClosedBranch.tame`. This uses the prime-to-characteristic conditions for both Weyl group orders. The list product then has measured realizations on both sides. `BranchTables.products` combines this with the retained construction for normalized families, using the face model statements for the two root data. It also assumes the global group order is prime to the characteristic.

`ProductRows` records the resulting two families with their face value and measurability properties. For such families `ProductRows.Comparison` asks for the generic spectra at eligible nodes and the supported comparison of the two original fine traces at each paired Levi. On the second side the Levi is transported by the order isomorphism of the full intervals. Eligibility is equivalent to admission, so the product values just computed give the ordinary inputs to `PairedTraceComparison`. With compatible trace normalizations this proves matching for the convolution. The spectral and normalization hypotheses remain explicit.
