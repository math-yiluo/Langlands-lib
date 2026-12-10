# Singleton factor for the first adjacent swap

`FirstPairStagesMaps` is the family of inner section maps for the swap from \((AB)C\) to \((BA)C\). Its singleton slot acts by the identity permutation on the one-block refinement of \(C\). If the inner maps are given by their intertwining integrals, `firstPairStagesInducingMaps_singleton_apply` shows that the transported singleton map fixes each vector of the twisted representation of \(C\).

The proof uses `intertwiningIntegral_one_apply` after identifying the singleton permutation. `coarseStagesPairFactorsRank_apply` identifies the transported target evaluation with the evaluation in \((BA)C\). The source and reordered target use the same one-block evaluation, so composing with the inverse of the source equivalence recovers the original vector.
