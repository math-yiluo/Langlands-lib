# Products and the first reordering in the rational family

For the mixed rectangle of AGIKMS Theorem 6.5.1, `ProductGeometry` combines a rational system of chambers and masses with closedness and continuity for the standard parabolics, finiteness of the chamber set, the chamber distance axioms and compatibility of the quotient measures for that distance.

`CommonSource.dense` starts at the sorted flag, which belongs to the chamber set by the inclusion of the visited flags. The original smooth inducing representation and its valuation coordinates identify the common twists. The compact pictures and regular measures of `FlagRegularPairs`, together with the meromorphy and integral formulas of the common source, supply the hypotheses of `DenseProducts.of_criterion`. This gives the additive products and diagonal identity on a common dense open set.

With the Arthur factors, `axisOfAdjacent` uses the p-adic adjacent-axis statement. The hypotheses include detection of nonzero restricted coroots by the weights and the adjacent normalization tests on this very family. In addition to the dense products, the rational system provides the flat extensions and Iwasawa decompositions. This yields regular normalized values at imaginary parameters and the source axis laws. `upperOfAdjacent` uses the latter twice, producing a comparison for the first reordering and all four products of the upper rectangle at imaginary parameters off the zeros of one nontrivial entire function.

Both general criteria are inputs here. This reduction does not establish the adjacent tests or the compatibility of measures. A common source with the requisite Arthur factors can be obtained from `arthurRationalSource` under its mass and scalar hypotheses.
