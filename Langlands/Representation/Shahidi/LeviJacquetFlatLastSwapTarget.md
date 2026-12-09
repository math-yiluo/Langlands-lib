# Rank transport for the last adjacent Jacquet target

The last adjacent permutation of \(A,B,C\) leaves the first outer slot
of \(A(BC)\) fixed and reverses the pair in the second. Its induced data
agree with those of \(A(CB)\) along the equality
\(a+(b+c)=a+(c+b)\), where \(a,b,c\) denote the positive ranks.
`lastPairSwapSourceRankCast` and `lastPairSwapFlatRankCast` give the
coarse and flat transports. The group reindex keeps the matrix entries
in the same positions.

The proof checks sizes, smooth block families, and parameters in each
inner slot. `lastPairSwapTargetStages` then applies
`coarseStagesRankCast_coarseStagesEquiv` and the ordered comparison
`lastPairStagesFlatCast_coarseStagesEquiv` for \(A,C,B\).

This identifies the target stage model for the last adjacent permutation
in the induction-in-stages argument of Shahidi, *On Certain L-Functions*,
American Journal of Mathematics 103 (1981), §3.2.
