# Proof of the Tits facts at admissible choices from pinned dual groups

Module `Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinnedProof`. It proves
`Weil.DeltaIIITwoChoiceTitsFromPinnedStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilCoherenceTitsFromPinned`) as the theorem
`Langlands.Endoscopy.TransferFactor.Weil.deltaIIITwoChoiceTitsFromPinned`, and defines nothing
else.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
§2.1 (the Tits representatives `n(ω)` of Weyl group elements for a splitting of the dual group).

## Proof

Assume the three statements `Cover.PinnedDualGroup.SimpleTitsExistsStatement`,
`SimpleTitsUniqueStatement` and `BraidStatement`, and `Weil.DeltaIIITwoChoicePinnedStatement`.
Fix the data, a strongly regular `γ_G` and admissible choices `c`.

1. `DeltaIIITwoChoicePinnedStatement` gives that `c.rootDatum` is reduced and a pinned dual group
   `Ĝ_c` realized in `L` with torus embedding `c.dualTorus` and simple root homomorphisms
   `c.rootHom`. It also gives that `c.rootDatumH` is reduced, that the fibre of `D.group` over `1`
   is connected, and a pinned dual group `Ĥ_c` realized in `D.group` with torus embedding
   `c.dualTorus` and simple root homomorphisms `c.rootHomH`.
2. The `Δ_III₂` field of `IsQuasiSplitChoice` (through `IsDeltaIIITwoValue` and
   `IsDeltaIIITwoCocycle`) gives `IsDualSplitting` for both splittings, hence injectivity of
   `c.dualTorus`.
3. `simpleLifts_of_pinnedDualGroup` (module
   `Langlands.Endoscopy.TransferFactor.WeilCoherencePinnedProof`) gives
   `DualTits.SimpleLifts L.group c.base c.dualTorus c.rootHom` from `Ĝ_c` and the three Tits
   statements, and `DualTits.SimpleLifts D.group c.baseH c.dualTorus c.rootHomH` from `Ĥ_c`.
   Simple dual Tits elements depend on the root homomorphisms only on the simple root in
   question, so agreement of the root homomorphisms on the simple roots is enough.
4. `isDualTitsRigid_of_simpleLifts` (same module) gives `IsDualTitsRigid` on both sides from
   `SimpleLifts`, reducedness and the injectivity of `c.dualTorus`. Each dual Tits element is the
   Tits representative of its Weyl element (`DualTits.eq_tits`), which acts on `c.dualTorus(T̂)`
   as that element (`DualTits.tits_conj`). The Weyl group acts faithfully on `T̂`
   (`DualTits.autDual_injective`).

The change-of-choices result `ChiChoiceChangeStatement` is not used.
