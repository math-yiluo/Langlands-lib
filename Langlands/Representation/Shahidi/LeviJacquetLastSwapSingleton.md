# Singleton factor for the last adjacent swap

`LastPairStagesMaps` is the family of inner section maps for the swap from \(A(BC)\) to \(A(CB)\). Its first slot acts by the identity permutation on the one-block refinement of \(A\). If the inner maps are given by their intertwining integrals, `lastPairStagesInducingMaps_singleton_apply` shows that the transported singleton map fixes each vector of the twisted representation of \(A\).

`lastPairStagesTargetFactors_apply` applies `coarseStagesPairFactorsRank_apply` to identify the pulled-back and ordered target evaluations on corresponding inner sections. In the singleton slot the source and reordered target use the same one-block evaluation. The proof uses `intertwiningIntegral_one_apply` to fix the inner section and cancels the source equivalence with its inverse.
