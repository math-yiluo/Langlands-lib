# Transports of pinnings from pinned dual groups (proof)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealizationProof`, namespace
`Langlands.Endoscopy.TransferFactor.Weil`. It proves
`Weil.SplittingChangeTransportReductionStatement` (module
`TransferFactor.WeilSplittingTransportRealization`) as the theorem
`Weil.splittingChangeTransportReduction`.

## Proof

The proof introduces the four hypotheses and all the data of
`Weil.SplittingChangeTransportStatement`. It then applies `Weil.exists_twistData_pinningTransport`
(module `TransferFactor.WeilSplittingTransportInputs`), whose conclusion is the body of that
statement. The mathematics is in that module:

1. Reducedness and unique simple Tits elements come from `DeltaIIITwoChoiceTitsStatement`.
2. The twist data come from the χ-data embeddings of the field `deltaIIITwo` of
   `IsQuasiSplitChoice`, with `δ` the Galois action on the root pairing.
3. The two embeddings `T̂ → Ĝ` are conjugate by an element of `Ĥ`
   (`Weil.exists_conj_dualTorus_of_isQuasiSplitChoice`, module
   `TransferFactor.WeilDualTorusConjugacy`, using `Cover.PinnedDualGroup.SimpleTitsExistsStatement`).
4. With the pinned dual groups of `Weil.RegularChoiceSplittingRealizationStatement`, applied at
   the strongly regular `γ_G` of the transport statement, step 3 is the torus
   hypothesis of `Cover.PinnedDualGroup.SplittingConjugacyStatement`. That statement gives the
   conjugator commuting with the section and the transport of pinnings.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2).
