# The first adjacent intertwining integral in Jacquet induction in stages

The refinement of \((AB)C\) has the pair \(A,B\) in its first slot and the
singleton \(C\) in its second slot. `firstPairStagesBlocks` and
`firstPairStagesParameters` give the representations and their three complex
twists on that refinement. `firstPairStagesFactors` identifies the two inner
inductions with the normalized product of the twisted pair and the twisted
singleton, using `leftNestedFactorEquiv`. The comparison
`leftNestedToFlat_eq_withFactors` identifies the resulting ordered flattening
with `leftNestedToFlat`.

`firstPairStagesFlatCast_coarseStagesEquiv` identifies the flattened section
with the ordered Jacquet section in \(A,B,C\). The proof removes the outer zero
twist, applies the inner factor equivalences, and uses the comparison of the
coarse and ordered induction maps.

`firstPairStages_integral` takes signed intertwining integrals for the two
inner slots and for the flat first adjacent permutation. It identifies the
value on the transported source section with the induced map of the two
inner integrals followed by the target induction in stages and its flat
transport. The hypotheses include admissibility of the inducing factors and
the integral identities for the actual maps. The proof uses
`blockDiagonal_integral_inStages` after applying the source comparison.

This is the \((AB)C\) specialization of the block-diagonal integral in
stages. The underlying use of induction in stages for products of
intertwining operators follows Shahidi, *On Certain L-Functions*,
American Journal of Mathematics 103 (1981), Proposition 3.2.1 and the
discussion in §3.2.
