# The change of `a`-data for `Δ_I`, from the change of its values (`Weil` data)

Module `Langlands.Endoscopy.TransferFactor.WeilADataChangeValueReduction`.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), Lemma 3.2.C (p. 23).

The module proves `Weil.DeltaIADataChangeFromValueStatement` (module
[`WeilRelativeSteps`](WeilRelativeSteps.md)) as the theorem `Weil.deltaIADataChangeFromValue`:

`Weil.DeltaIChoiceValueEqStatement → Weil.DeltaIValueADataChangeStatement →
Weil.DeltaIADataChangeStatement`.

The proof is the proof of `deltaIADataChangeFromValue` (module
[`ADataChangeValueReduction`](ADataChangeValueReduction.md)), which proves the same implication
for `IsQuasiSplitTransferData`. That proof never uses the fixed data. The proof here passes the
hypothesis `Weil.IsQuasiSplitTransferData` on to the two hypotheses of the statement and uses no
field of the structure.

## Proof

Fix the data and the choices `c` and `c' = { c with aData := aData }` with the hypotheses of
`Weil.DeltaIADataChangeStatement`. Write `a = choiceWithTorus a₀ c.inclusion c.isMaximal`.

1. The admissibility of `c` contains a value of `Δ_I` (the field `IsQuasiSplitChoice.deltaI`).
   So `isDeltaIValue_deltaI` (module `Langlands.Endoscopy.TransferFactor.SplittingInvariant`)
   shows that `v₀ = deltaI F K a dsc c.aData c.sT` satisfies `IsDeltaIValue` for `c.aData`.
2. `Weil.DeltaIValueADataChangeStatement`, applied to `c`, `aData` and `v₀`, shows that
   `v₀ * aDataChangeFactor ρ R RH c.chi c.aData aData` satisfies `IsDeltaIValue` for `aData`.
3. `Weil.DeltaIChoiceValueEqStatement` is applied to the admissible choices `c'`, whose
   `a`-data are `aData` and whose other fields are those of `c`. It identifies this value with
   `deltaI F K a dsc aData c.sT`. This is the equation of `Weil.DeltaIADataChangeStatement`.

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
