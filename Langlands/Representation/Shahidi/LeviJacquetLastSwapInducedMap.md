# Induced map for the last adjacent swap

Regard \(A(BC)\) as induction from the twisted singleton \(A\) and the twisted pair product \(BC\). The adjacent swap of the trailing blocks gives the target \(A(CB)\). Entry-preserving rank transport identifies the two rank presentations of the pair.

`lastPairStagesTargetFactors` pulls the ordered target factor equivalences back to the ranks of the source. It uses `coarseStagesPairFactorsRank` with the equalities of the swapped and ordered refining data from `LeviJacquetFlatLastSwapTarget`. `lastPairStagesInducingMaps` conjugates an intertwiner in each slot by the source factor equivalence and the pulled-back target equivalence.

`lastPairStagesRankCast_inducedBlockMap` specializes `coarseStagesSourceRankCast_inducedBlockMap` to these data. After removal of the zero outer twists and transport of the target rank, the operator on sections is induced from the two transported factor maps.
