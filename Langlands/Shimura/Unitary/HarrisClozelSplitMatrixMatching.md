# Matching in an auxiliary split matrix chart

Let $v$ be a finite place of the totally real field split in the CM extension, and $p$ a place above it. Given a matrix splitting of the algebra at $p$, `splitMatrixPadicChart` takes the actual division group points at $p$ to the general linear group with the canonical p-adic topology. `exists_split_matrix_matching_measures` gives Haar measures on the two local groups over $v$ that work for every pair of Schwartz–Bruhat functions in this chart, using spherical Haar measure for the convolution.

For `SplitMatrixTests` attached to an admissible representation, `hasSplitRegularSupport_of_matrixTests` establishes `HasSplitRegularSupport` for any families agreeing above $v$ with the two split division functions and at $v$ with the split unitary function. Other entries are unrestricted.

## Origin and proof

Transport `splitLocalChartContinuousEquiv` along `FiniteAdelicGL.localGL_topology_eq` by changing only the target topology in the continuity proofs. Apply `exists_split_matching_measures` to this chart. By `splitDivisionFunctions_apply` the second entry uses the local involution into the first component. Multiplicativity of the chart identifies the twisted product with the product in `SplitMatrixTests.productRegularSupport`. The ordinary test is the convolution pulled back by the inverse split identification followed by the same chart, so `SplitMatrixTests.regularSupport` gives the second condition.
