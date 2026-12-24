# Conjugators between the Γ-splittings of admissible choices from transports of pinnings

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingTransportReduction`. The theorem
`Weil.splittingChangeConjugatorOfTransport` proves
`Weil.SplittingChangeConjugatorOfTransportStatement` of
`Langlands.Endoscopy.TransferFactor.WeilSplittingTransport`: under
`Weil.SplittingChangeTransportStatement`, `Weil.SplittingChangeConjugatorStatement` holds.

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271, §2.6, (2.6.1) and (2.6.2). The matrix computation is in
`Langlands.Endoscopy.TransferFactor.SplittingChangeTransport`.

## Proof

Fix the data, `γ_G`, the admissible choices `c` and the admissible changed choices, as in
`Weil.SplittingChangeConjugatorStatement`.

1. `Weil.SplittingChangeTransportStatement` gives, on each side, the reducedness of the root
   pairing, a lift `δ`, an element `g`, a Weyl element `ω`, twist data `H`, `H'` for the old and
   the new Γ-splitting, the transport `IsPinningTransport … g ω`, and the commutation of `g` with
   the section.
2. The value field `deltaIIITwo` of `IsQuasiSplitChoice` for `c` contains
   `IsGaloisRootPairing ρX ρY c.rootDatum` and `IsGaloisRootPairing ρX ρY c.rootDatumH` (the first
   two conjuncts of `IsDeltaIIITwoValue`).
3. On each side, `isSplittingChangeConjugator_of_twistData` applied to these data and the χ-data
   `c.weilChi` gives the conjugator `IsSplittingChangeConjugator` with
   `h = g · n(ω) · j(u)` and the gauge-change products `gc(w)`.

The pair of the two conjugators is the conclusion of `Weil.SplittingChangeConjugatorStatement`.
