# Induced map for the first adjacent swap

Regard \((AB)C\) as induction from two factors, the twisted pair product \(AB\) and the twisted singleton \(C\). Exchanging the leading blocks changes the ordered target to \((BA)C\). The rank of the pair is recorded in a different order, so its representation is pulled back along the entry-preserving rank equivalence.

`firstPairStagesTargetFactors` pulls the ordered target factor equivalences back to the ranks of the source. It uses `coarseStagesPairFactorsRank` with the equalities of the swapped and ordered refining data from `LeviJacquetFlatSwapTarget`. `firstPairStagesInducingMaps` conjugates an intertwiner in each slot by the source factor equivalence and the pulled-back target equivalence.

`firstPairStagesRankCast_inducedBlockMap` specializes `coarseStagesSourceRankCast_inducedBlockMap` to these data. After removal of the zero outer twists and transport of the target rank, the operator on sections is induced from the two transported factor maps.
