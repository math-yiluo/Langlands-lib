# A common mixed family for the six rational integrals

This construction uses the six induced-module arrows in the flag model for the intertwining diagram of AGIKMS, Theorem 6.5.1, p. 114. Its purpose is to retain the full initial integral formulas on both paths when an ordered pair occurs more than once.

`Rectangle.sourceOrders` takes the rational valuation data at the sorted flag. `source_twists` identifies the source representation with the unramified twist by these data by definition. `visited_projection` verifies closedness and continuity of the Levi projection at all six visited parabolics. For the five pulled-back flags it uses the corresponding `Series.atLift`.

`mixedSource` uses the mass tests to identify the six quotient measures. It applies `InitialPair.assembleTwists` with the compact pictures of the visited flags and the diagonal identity from unit orbit mass. Hence even disjoint domains for repeated entries are permitted. The resulting entries give the six initial tests by `initialTests`. `arthurMixedSource` specializes this construction to the Arthur normalizing factors, using `ScalarRatio.frame` with the chamber distance and detection of nonzero restricted coroots by the twisting weights.

The lift must belong to the compact subgroup. The construction assumes the mass and scalar tests, the indicated conditions on the horizontal scalar, inclusion of the visited flags in the ambient set, compact open covering of the radicals and unit diagonal masses there, and meromorphic integral continuations for unlisted off-diagonal pairs. It does not establish the normalized product or regularity laws on the imaginary axis.
