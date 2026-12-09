# Rank transport for the first adjacent Jacquet target

The rank of a normalized induction is unchanged by permuting its block
sizes. Different orders and bracketings express that rank by different
natural-number sums. `coarseStagesSourceRankCast` and
`coarseStagesFlatRankCast` identify the coarse and flat spaces when their
refinements, smooth block families, and parameters agree along an
equality of total ranks. The target action is pulled back along the
entry-preserving reindex of the general linear group.

`coarseStagesRankCast_coarseStagesEquiv` proves that these two transports
commute with induction in stages. Eliminating the rank and data
equalities reduces the square to the same stage map on both sides.
`shape_heq_of_rankCast`, `refinement_heq_of_cast`,
`refinedFamily_heq_of_cast`, and `blocks_heq_of_rankCast` let one establish
the data equalities slot by slot.

For the first adjacent transposition of \(A,B,C\), the permuted refinement of
\((AB)C\) has the reversed pair in the first slot and \(C\) in the second.
Its block lengths, smooth factors, and parameters agree with those of
\((BA)C\) at the reindexed rank. The proof checks these data in the two
outer slots and their inner slots. `firstPairSwapTargetStages` then applies
the commuting square and `firstPairStagesFlatCast_coarseStagesEquiv` to
identify the resulting section in the ordered Jacquet model \(B,A,C\).

The calculation uses the ordered and consecutive induction-in-stages
maps. This is the change of model associated to the first adjacent
permutation in the induction-in-stages argument of Shahidi,
*On Certain L-Functions*, American Journal of Mathematics 103 (1981),
§3.2.
