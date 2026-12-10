# The permuted coarse target in ordered stages

Exchanging the two outer blocks of \(A(BC)\) puts the refinement in order
\((BC)A\). The rank equality is \(a+(b+c)=(b+c)+a\), where \(a,b,c\)
denote the positive ranks of the three blocks. The two inner refinements,
their inducing families and their parameters agree slot by slot.

`firstPastPairCoarseTargetRankCast` identifies the coarse sections in these
two descriptions. `firstPastPairCoarseTargetSection` converts the ordered
coarse section to the pair model. `firstPastPairCoarseTargetStages` compares
the resulting flat sections. The proof uses `coarseStagesRankCast_coarseStagesEquiv` to
commute flattening with the rank cast. The factor identification
`zeroTwistPairProductEquiv` and its inverse cancel in the ordered flat
source. This supplies the target comparison for refining the exchange of
\(A\) with \(BC\).
