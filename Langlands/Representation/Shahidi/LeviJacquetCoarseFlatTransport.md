# The fine integral for the coarse exchange

For the consecutive blocks \(A,B,C\),
`lastPairStagesFlatSource_heq_firstPairStagesFlatSource_regroup` compares the raw
flat sections of \((AB)C\) and \(A(BC)\) after Jacquet regrouping. It composes
the comparisons with canonical ordered flattening and the rank transport in
`leviJacquetRegrouping_flat_heq`.

`firstPastPair_coarseFlatIntegral_transport` transfers the length-two integral
to `firstPastPairCoarseRefinedPermutation`, the refinement of the coarse
exchange \(A(BC)\to(BC)A\). The flattened shapes, inducing families and
exponents agree after rank reassociation.
`refinedPermutation_firstPastPair` identifies the refined coarse permutation
with the two adjacent transpositions in composition order, so
`exists_intertwiningIntegral_of_rankShape_heq` preserves the integral and its
pointwise values under these identifications.
