# Induced maps with rank transport of the coarse target

`coarseStagesPairFactorsRank` transports the outer factor identifications of a two-block induction in stages to the original block ranks. It uses heterogeneous equalities of the two presentations of the refining data. On each target factor, the group action is pulled back along the entry-preserving rank cast. The theorem `coarseStagesPairFactorsRank_apply` identifies the values of the original and transported factor equivalences on corresponding sections.

`zeroTwistPairProductEquiv` removes the zero outer twists and then applies the factor equivalences to identify the resulting induction with the ordered two-block product. The theorem `coarseStagesSourceRankCast_inducedBlockMap` expresses a blockwise map in these ordered products after transport to the target rank. The result is `twoBlockInducedMapRank` of the two transported factor maps.

The proof eliminates the rank and data equalities, applies `inducedBlockMap_zero_factorEquiv`, and compares evaluations of sections using `twoBlockEval_inducedMapRank`. At equal ranks the inverse rank cast fixes the evaluation point, and the two tensor maps agree slot by slot. This gives the change of outer realizations for a blockwise operator in Shahidi's induction-in-stages argument in *On Certain L-Functions*, American Journal of Mathematics 103 (1981), pp. 338–340.
