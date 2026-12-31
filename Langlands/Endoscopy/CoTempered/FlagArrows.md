# Six entries on the source Levi

For the two composites of AGIKMS, Theorem 6.5.1 (p. 114), `ScalarTests` compares the six scale ratios with the inverse factors on the original Levi near the respective initial parameters. The horizontal ratios include the same multiplier $\kappa$. These scalar comparisons are hypotheses.

`nonvanishing` obtains one nonzero value of each scale ratio from `ScalarTests`, entire quotient presentations of the factors on the visited pairs and generic nonvanishing of $\kappa$. Indeed the generic nonvanishing set of the product must meet any neighborhood of the initial point. Otherwise an entire function nonzero somewhere would vanish there and hence everywhere. This is `ScalarRatio.initial_ne`. The six points need not coincide.

Assume the horizontal representative belongs to the compact subgroup. `arrows` uses the calibrations and the six nonvanishing results to give `InitialPair` data in traversal order, first the reordering, long and bottom arrows, then the sorted reflection, reordering and long arrows. Each first entry uses the original coordinates. The others are pulled back by the corresponding partial lifts. Their representatives lie in the compact subgroup because the reordering and long steps use the identity and the horizontal representative is compact. `arrows_mem` checks the endpoints against `visited` using equality of the total lifts for the final target.

For a common family satisfying `Fits` for all six arrows, `initialTests` restricts these integral formulas to the neighborhoods given by the chambers and combines them with `ScalarTests`. This gives `InitialTests` for the normalized construction.
