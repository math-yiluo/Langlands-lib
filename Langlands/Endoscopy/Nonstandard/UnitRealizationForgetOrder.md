# Full Levi realization without a condition on the order of the common action

The theorem `Langlands.Endoscopy.Nonstandard.unitRealizationOfPrescribedDiagrams`
proves `Langlands.Endoscopy.Nonstandard.UnitRealizationStatement` from
`Langlands.Endoscopy.Nonstandard.UnitTransferReduction`.
It is a corollary of `PrescribedDiagrams.unitRealization` in
`Langlands.Endoscopy.Nonstandard.UnitRealizationProof`. That theorem realizes
the full Levi comparison for hyperspecial indicators in characteristic zero
as used in Waldspurger, *L'endoscopie tordue n'est pas si tordue*, §§1.7 and 4.10.

For each rank bound `n`, take the bound `N` given by the theorem with
prescribed diagrams. Apply it to the given triple, integral models, measures
and test functions. Keep the residue characteristic and lattice conclusions,
the common action, full Levi pair, unramified quotient, invariant frame and
both stable Lie families. The only conjunct omitted says that the residue
characteristic does not divide the order of the acting group. Since the
families and all their data stay the same, the implication from
`FullLeviIdentity` to `SumsMatch` applies unchanged.
