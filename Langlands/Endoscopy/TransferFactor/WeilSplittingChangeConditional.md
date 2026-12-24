# The splitting step of LS Theorem 3.7.A from named inputs (statement, Weil-type data)

Module `Langlands.Endoscopy.TransferFactor.WeilSplittingChangeConditional`. It states one
implication and proves nothing.

## Statement

`Weil.DeltaZeroSplittingChangeConditionalStatement : Prop` (universe `u`) is the implication

```
Weil.DeltaIIITwoChoiceValueEqStatement → Weil.DeltaIIITwoChoiceCocycleClassStatement →
  Weil.DeltaIIITwoChoiceTitsStatement → Cover.PinnedDualGroup.SplittingConjugacyStatement →
  Weil.RegularChoiceSplittingRealizationStatement → Weil.DeltaZeroSplittingChangeStatement
```

(the conjugacy statement at universes `u, u, u`). Its conclusion
`Weil.DeltaZeroSplittingChangeStatement` (`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`)
says: for quasi-split `G`, fixed data satisfying `Weil.IsQuasiSplitTransferData` and strongly
regular `γ_G`, if admissible choices `c` for `(γ_H, γ_G)` stay admissible when the fields `sT`,
`rootDatum`, `base`, `rootDatumH`, `baseH`, `dualTorus`, `rootHom`, `rootHomH` are replaced, the
two choices have the same `deltaZero`.

The five inputs, with the modules that state them:

| Input | Module | Content (Langlands–Shelstad) |
| --- | --- | --- |
| `Weil.DeltaIIITwoChoiceValueEqStatement` | `WeilRelativeSteps` | §3.5: every value of `Δ_III₂` for the data of an admissible choice is the factor `deltaIIITwo` |
| `Weil.DeltaIIITwoChoiceCocycleClassStatement` | `WeilRelativeSteps` | §2.5–§2.6, §3.5: the functions `a` of `IsDeltaIIITwoCocycle` are 1-cocycles of `W` in `T̂` and differ by coboundaries |
| `Weil.DeltaIIITwoChoiceTitsStatement` | `WeilCoherenceTits` | §2.1, §2.6: for the Γ-splittings of `ᴸG` and `𝓗` carried by admissible choices, the root pairing is reduced and the simple dual Tits representatives exist uniquely, satisfy the braid relations and are rigid |
| `Cover.PinnedDualGroup.SplittingConjugacyStatement` | `Langlands.Endoscopy.Cover.PinnedDualGroupChange` | §2.6.1: two pinned dual groups in the same matrix L-group with a common pinned Weil section and torus embeddings conjugate up to the Weyl group are related by a transport whose conjugator commutes with the section |
| `Weil.RegularChoiceSplittingRealizationStatement` | `WeilSplittingTransportRealization` | §2.6: for strongly regular `γ_G`, the Γ-splittings of admissible choices are the pinnings of pinned dual groups realized in `ᴸG` and `𝓗`, with `s₀` and `sH` pinned Weil sections (`Weil.ChoiceSplittingRealizationStatement` of `WeilChoiceSplittingRealization` with the added hypothesis `IsStronglyRegularPoint F K γG`) |

(Modules without a prefix are in `Langlands.Endoscopy.TransferFactor`.)

## Source

R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987),
219–271: Theorem 3.7.A (p. 28) and the remark after its proof (p. 29), with (2.6.1) and (2.6.2)
(p. 19). In LS the independence of `Δ_0` from the Γ-splitting and the Borel subgroup is argued
directly. The five inputs are what the matrix-model route of the Library uses at that point: the
first two make `Δ_III₂` a function of the cohomology class of `a`, and the last three supply the
conjugation of one Γ-splitting into another that LS quote from Kottwitz in (2.6.1).

## Use

The implication isolates exactly which inputs the splitting step needs, so that
`Weil.DeltaZeroSplittingChangeStatement` follows from proofs of the five inputs. The existence of
simple Tits elements in pinned dual groups (`Cover.PinnedDualGroup.SimpleTitsExistsStatement`) is
not an input: the Library proves it (`Cover.PinnedDualGroup.simpleTitsExists`, module
`Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits`).
