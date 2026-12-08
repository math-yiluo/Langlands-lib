# Common distribution quotients for real Levi blocks

Two isomorphic realizations of the real Levi blocks admit distribution quotients from the same principal-series characters. The proof realizes a principal-series map onto the first block and its composition with the block equivalence as two distribution transforms with the same source. Parabolic induction gives the two ambient quotients, and reordering permutes their character lists and distributions together.

`RealLeviDistributions.chartTransport` applies the tensor product of the block coefficient maps to a compact Levi chart. On a principal-series input, `IsCommonRealLeviQuotient.compactRestriction_toLinearMap` compares the two quotient charts by this map. The proof expands the compact Levi slice as a finite sum of products and uses the specified block maps on each term.
