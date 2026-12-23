# The change of χ-data: reduction to the value and cocycles of `Δ_III₂` (statement)

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), (2.6.3), §3.3, Lemma 3.3.D (p. 25), §3.5, Lemma 3.5.A (p. 27), and the proof of
Theorem 3.7.A (p. 28).

The module `Langlands.Endoscopy.TransferFactor.ChiDataChange` states one proposition and does not
prove it.

## `DeltaZeroChiDataChangeReductionStatement`

    DeltaIIITwoChoiceValueEqStatement → DeltaIIITwoChoiceCocycleClassStatement →
      DeltaZeroChiDataChangeStatement

The three statements are:

* `DeltaIIITwoChoiceValueEqStatement` (module
  `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`): for admissible choices `c`
  (`IsQuasiSplitChoice`) with data satisfying `IsQuasiSplitTransferData` and a strongly regular
  `γ_G` (`IsStronglyRegularPoint`), every `v : ℂˣ` with `IsDeltaIIITwoValue … c.weilChi … v`
  equals the value `deltaIIITwo … c.weilChi …`. So `Δ_III₂` has exactly one value.
* `DeltaIIITwoChoiceCocycleClassStatement` (module
  `Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass`): under the same hypotheses, every
  `a` with `IsDeltaIIITwoCocycle … c.weilChi … a` is a 1-cocycle (`IsDualCocycle`), and any two
  such `a` differ by a coboundary.
* `DeltaZeroChiDataChangeStatement` (module `Langlands.Endoscopy.TransferFactor.RelativeSteps`):
  if `c` is admissible and so is `{ c with chi := chi, weilChi := weilChi }`, the choice `c` with
  its χ-data (both `chi` and the Weil forms `weilChi`) replaced, then the two choices have the
  same `deltaZero`. This is the χ-data step of the proof of LS Theorem 3.7.A.

## Why the two hypotheses

LS prove the χ-data step by Lemmas 3.3.D and 3.5.A. Write `χ'_α = χ_α ζ_α`. Lemma 3.3.D says that
`Δ_II` is multiplied by `∏_asymm ζ_α(α(γ)) ∏_symm ζ_α(δ_α)`, and Lemma 3.5.A that `Δ_III₂` is
multiplied by the inverse of that product. For Lemma 3.5.A, LS use (2.6.3): replacing `χ` by
`χ'` multiplies the χ-data embedding `ξ_T` by a 1-cocycle built from `ζ`, and similarly for
`ξ_{T_H}`. So a cocycle `a` of LS §3.5 for `χ` gives one for `χ'`, and LS evaluate the pairing
`⟨a, γ⟩` on cohomology classes.

In the Library, `deltaIIITwo` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwo`) is the
value picked by `Exists.choose` among the values `IsDeltaIIITwoValue`, and the multiplicativity
`IsTorusPairing.map_mul` of the pairing holds for 1-cocycles (`IsDualCocycle`). The value for
`χ'` computed from the cocycle built from `a` is therefore the value `deltaIIITwo` for `χ'` only
by the uniqueness `DeltaIIITwoChoiceValueEqStatement`. Splitting the pairing of the product of
cocycles uses that `a` is a 1-cocycle, the first part of
`DeltaIIITwoChoiceCocycleClassStatement`. LS's evaluation on classes takes both facts for
granted.

Provenance: derived. The statement is an internal step that splits the χ-data step of the proof of
Theorem 3.7.A into the facts about `Δ_III₂` above and the rest of the computation of
Lemmas 3.3.D and 3.5.A.
