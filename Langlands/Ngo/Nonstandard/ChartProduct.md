# The nonstandard comparison from charts and transverse torsors

This is a conditional reduction of the forward argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–8.8.7. It combines [support on geometric charts](StableChart.md), the [transverse calculation](Transverse.md) and the [local product reduction](LocalGlobalization.md).

## The good open

`TransverseCharts X C F` is data for two bounded constructible complexes on a finite type base over a finite field. On a smooth irreducible affine open of fixed relative dimension their ordinary cohomology sheaves are lisse. At each finite point there, `TransverseAt` gives compatible identifications of the graded stalks with translation invariants for two torsors, including the Frobenius operators, and a finite surjection between the neutral groups. This is the input for the isogeny calculation of §8.8.5.

For each member of a support cover, the pullbacks of both perverse gradings must satisfy `HasStableChart`. The two chart presentations may differ. Each member must be dense in its ambient scheme in the cover. `TransverseCharts.goodOpen` constructs the two supported lifts by `SupportCover.hasSupportedLift_of_charts`, assuming the three statements on character averaging, symmetry and stable support. `TransverseCharts.comparison` then applies the [arithmetic comparison](SupportedProduct.md) on the separated base. The result is a common arithmetic semisimplification in each perverse degree. When the complexes realize specified stable gradings, `TransverseCharts.stableComparison` gives their stable comparison.

## Passage to local pairs

`TracePair.HasCharts` requires these data on a separated base over the field of the global actions. The two complexes must realize the respective stable fibres at the same finite point of the base. That point can be outside the transverse open. Applying `goodOpen` without changing the complexes or point yields `TracePair.Realized`.

`LocalPair.HasChartProducts` requires integral and Picard models on both sides, scheme presentations, fixed field and neutral kernel conditions, and paired global products with such charts over every sufficiently large positive extension degree of the residue field. The complexes and base may depend on the extension. `nonstandard_of_chart_products` constructs the supported products degree by degree and applies `nonstandard_of_supported_products` to obtain the universal [nonstandard statement](FundamentalLemma.md). This implication leaves the geometric constructions and the three general support statements open. It does not use the comparison on the whole anisotropic locus or the reverse argument of §8.8.8.
