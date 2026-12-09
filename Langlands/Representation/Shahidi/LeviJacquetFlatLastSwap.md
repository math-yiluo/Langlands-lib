# The last adjacent intertwining integral in Jacquet induction in stages

The refinement of \(A(BC)\) has a singleton in its first slot and a pair
in its second slot. `lastPairStagesBlocks` and `lastPairStagesParameters`
give the two families and their parameters. `lastPairStagesFactors`
identifies their inner inductions with the twisted singleton and the
normalized product of the twisted pair.

`lastPairStagesFlatCast_coarseStagesEquiv` identifies the flattened section
with the ordered Jacquet section. The proof removes the outer zero twist
and uses `rightNestedFactorEquiv` in
`coarseStagesOrderedCast_coarseStagesEquiv_withFactors`. The comparison
`rightNestedToFlat_eq_withFactors` identifies the resulting ordered flattening
with `rightNestedToFlat`.

`lastPairStages_integral` takes signed intertwining integrals for the two
inner slots and for the flat last adjacent permutation. It identifies the
flat value on the transported source with the induced map of the inner
integrals followed by the target stage map and flat transport. The
hypotheses include admissibility of the inducing factors and the
intertwining integral identities for the three maps. The proof applies
`blockDiagonal_integral_inStages` after identifying the source.

The specialization uses the singleton and pair refinement in the
induction-in-stages argument of Shahidi, *On Certain L-Functions*,
American Journal of Mathematics 103 (1981), §3.2.
