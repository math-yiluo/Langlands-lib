# The change of `a`-data for `Δ_I`, from the change of its values (proof)

The module `Langlands.Endoscopy.TransferFactor.ADataChangeValueReduction` proves
`DeltaIADataChangeFromValueStatement` (module
`Langlands.Endoscopy.TransferFactor.ADataChangeValue`) as the theorem
`deltaIADataChangeFromValue`:

`DeltaIChoiceValueEqStatement → DeltaIValueADataChangeStatement → DeltaIADataChangeStatement`.

## Proof

Fix the data and the choices `c`, `c' = { c with aData := aData }` with the hypotheses of
`DeltaIADataChangeStatement`; write `a = choiceWithTorus a₀ c.inclusion c.isMaximal`.

1. The admissibility of `c` contains a value of `Δ_I` (the field `IsQuasiSplitChoice.deltaI`),
   so `isDeltaIValue_deltaI` (module `Langlands.Endoscopy.TransferFactor.SplittingInvariant`)
   shows that `v₀ = deltaI F K a dsc c.aData c.sT` satisfies `IsDeltaIValue` for `c.aData`.
2. `DeltaIValueADataChangeStatement`, applied to `c`, `aData` and `v₀`, shows that
   `v₀ * aDataChangeFactor ρ R RH c.chi c.aData aData` satisfies `IsDeltaIValue` for `aData`.
3. `DeltaIChoiceValueEqStatement`, applied to the admissible choices `c'`, whose `a`-data are
   `aData` and whose other fields are those of `c`, identifies this value with
   `deltaI F K a dsc aData c.sT`. This is the equation of `DeltaIADataChangeStatement`.

The theorem uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
