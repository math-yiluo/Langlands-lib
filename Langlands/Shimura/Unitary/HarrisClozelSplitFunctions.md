# Functions in a split chart

Let $v$ be a split finite place of the real subfield, and choose one of the two places $p$ of the CM field above it. Use a topological group isomorphism $e$ from the local division group at $p$ to a group $H$ with a Borel Haar measure. For any two Schwartz–Bruhat functions on $H$, `splitDivisionFunctions` puts the first at $p$ via $e$ and the second at the conjugate place via the local involution followed by $e$. Its remaining entries are zero. `splitUnitaryFunction` pulls their convolution back along the identification of the unitary group at $v$ with the first component and then $e$.

`exists_split_matching_measures` gives two Haar measures on the factors over $v$ such that these functions satisfy `IsMatchingFactor` for every pair of Schwartz–Bruhat functions. The coordinate group is arbitrary subject to the given hypotheses, so the construction also applies to a matrix chart.

## Origin and proof

This is the split matching construction of `isPlaceFactorStableMatching_split` in arbitrary topological group coordinates. Pull the measure back through the chart and then the involution to determine the measures on both CM components. Transport their product to the division factor and the first measure to the unitary factor. These choices precede the choice of tests. `splitPlaceConjugatePair` identifies all the required CM entries, and homeomorphisms preserve local constancy and compact support. `finiteDivisionProduct_split` evaluates the division product. The inverse involution cancels in the second test, and `Hecke.convolutionIntegral_comp_continuousMulEquiv` changes variables in the convolution. The split matching theorem now applies with the chosen measures.
