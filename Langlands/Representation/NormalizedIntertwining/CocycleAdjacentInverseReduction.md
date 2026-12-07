# Reduction of the adjacent inverse to two-block gamma composition

`adjacentGammaComposition_of_twoBlock` chooses rational presentations for
the standard pair and its swap. The two pair entries are the original
adjacent blocks, so their gamma certificates specialize to the pair. The
surjective parameter projection selects the two adjacent parameters.
Intersecting the open set for the pair scalar identity with the dense
regular loci of the two presentations gives a nonempty open set. Its
preimage is open and nonempty. On that preimage, `adjacentScalar_of_pairScalar`
transfers the pair composition to the ambient one by comparing the compact
restrictions in induction in stages.

`normalizedAdjacentInverseReduction` applies
`normalizedAdjacentInverse_of_gammaComposition`. The two gamma values give
the required product of normalizing factors on a common regular open set.
Continuation then gives the cleared normalized inverse at every parameter.
