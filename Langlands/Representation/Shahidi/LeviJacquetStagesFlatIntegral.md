# Flat integrals for the ordered adjacent swaps

The first swap exchanges \(A,B\) in \((AB)C\). The last swap exchanges \(B,C\) in \(A(BC)\). In each case the other coarse block is a singleton. The factors are smooth representations over a \(p\)-adic field with determinant complex-power parameters attached to their individual blocks.

`firstPairStagesFlatten` and `lastPairStagesFlatten` transport an ordered nested section back to the zero-twist stage model. They apply the coarse induction-in-stages equivalence and the ordered flat cast. The corresponding `_apply` equations cancel the passage to the ordered nested section. `firstPairStagesFlatTarget` and `lastPairStagesFlatTarget` send the raw permuted flat section to the ordered twisted target by undoing the block-diagonal target cast, reindexing the ambient rank, and applying the ordered flat cast.

`firstPairStagesFlatIntegral` and `lastPairStagesFlatIntegral` compare the flat signed integral with the ordered adjacent section map. They assume admissible inner factors and use a common scalar Haar measure for the inner and flat integrals, with the measure assumed sigma finite. Each proof applies `blockDiagonal_integral_inStages`, cancels its target cast, and commutes the rank transport with induction in stages. The ordered swap identity from `LeviJacquetStagesOrderedSwap` then identifies the target with the flattening of the ordered adjacent section.

These are section-level identities underlying the successive adjacent operators in the multiplication of local coefficients, as in Shahidi, “On Certain L-Functions,” §3.2, and “Fourier transforms of intertwining operators and Plancherel measures for \(GL(n)\),” pp. 103–104. The Lean proofs derive the identities from the block-diagonal integral and rank-cast formulas.
