# Positive weights on the corrected covering spectrum

`KPTraceCoverData.CorrectedPlaces.HasPositiveWeightFormula` asks for the
`WeightFormula` of `KPTraceCorrectedDistribution` with a scalar in
`IsKPPositiveWeight`. One scalar must work for every allowed quotient
measure, summand with the given central action, and test tensor. The
archimedean block value and the realization by the given tensor operator
are still hypotheses of the weight formula.

`exists_positiveWeightFormula` derives this property from `RealizesTensor`
with strictly positive covering normalization, the prescribed cutoffs,
Haar data, positive selected scales and the stated coordinate homeomorphisms.
It refines the weight calculation through two separate positive factors.

## Compression in block coordinates

`exists_positiveKPCompressionScale` uses the Haar measure obtained from
the open range of the coordinate map with finite kernel. By
`kpSplitActionScale_positive` the corresponding split action scale is
positive. The cutoff compression integral and the normalized split action
identity identify the compressed operator with this multiple of the block
operator. Changing the central test with its central measure held fixed
does not affect the scale.

`exists_positiveKPSummandCompressionScale` applies this calculation to the
covering block homomorphism. The block trace is the product of the finite
character values times the archimedean value, by the tensor convolution
calculation used in `KPTraceSummandCompression`.
`exists_positiveBlockScale` takes the local models from `DistributionBlock`,
the invariant subspace from `ArchBlockValue`, and the compact probability
Haar measure on the remaining levels. It uses the central character on the
quotient and a zero reference test for the fixed central measure to make
the same positive factor work throughout the block.

## Local factors and assembly

At a selected place `selectedDistribution` supplies the given positive
factor multiplying the isotypic character. At an added place
`positiveUnitDistribution` evaluates the corrected unit on the model with
a one-dimensional fixed space. The result is the central unit scale times
the order of the coefficient group times the Haar volume of the compact
open lifted subgroup. All three are strictly positive. The calculation
uses `kpTraceLevelIndicator_distribution` after change of coordinates.

`exists_positiveDistributionBlock` chooses these charts on the enlarged
finite set and multiplies their positive factors. Extending the selected
character values by one on the extra places preserves their product.
Finally `exists_positiveWeightFormula` chooses a block outside which the
units are normalized and the fixed lines are available. The block
compression factor times the finite product just computed is the required
positive weight. No sign condition is imposed on individual character
values.
