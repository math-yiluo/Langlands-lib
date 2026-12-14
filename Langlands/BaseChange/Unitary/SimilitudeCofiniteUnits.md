# Isolating tests from matching units almost everywhere

`SimilitudeCofiniteUnits D` specifies compact open subgroups of both finite adelic groups given by products of compact open local levels. At almost every place it requires the two indicators to satisfy `SimilitudeLocalTestsMatch` with the stabilizing condition off and comparison on, with ambient measures giving the levels mass one.

For each rational point, `SimilitudeCofiniteUnits.unitOutside` applies the compact containment result of `SimilitudeProductLevels` to its singleton. The point belongs to the base level almost everywhere, so `SimilitudeTraceNormalization.unitSum_pos` gives nonvanishing for every system of ordinary representatives there. The upper levels are invariant almost everywhere by the automorphism result in the same product level module. The proof takes the union of the exceptions to these properties and to unit matching and adds the three distinguished places.

`similitudeIsolatingTestsExist_of_cofiniteUnits` now applies `similitudeIsolatingTestsExist_of_unitOutside` with the given realization charts. This reduction leaves the construction of the product levels and the local unit comparisons as hypotheses.
