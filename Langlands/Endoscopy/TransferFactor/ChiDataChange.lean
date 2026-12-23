import Langlands.Endoscopy.TransferFactor.DeltaIIITwoCocycleClass
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness
import Langlands.Endoscopy.TransferFactor.RelativeSteps

/-! # The change of χ-data: reduction to the value and cocycles of `Δ_III₂` (statement)

Langlands–Shelstad, *On the definition of transfer factors*, Lemmas 3.3.D and 3.5.A: when the
χ-data `χ_α` are replaced by `χ'_α = χ_α ζ_α`, the factor `Δ_II` is multiplied by
`∏_asymm ζ_α(α(γ)) ∏_symm ζ_α(δ_α)` and the factor `Δ_III₂` by the inverse of that product. The
change of `Δ_III₂` is computed from one cocycle `a` of LS §3.5 for the χ-data `χ` (LS (2.6.3)).
That computation uses that `a` is a 1-cocycle, and that the value of `Δ_III₂` does not depend on
the cocycle used to compute it. This module states:

* `DeltaZeroChiDataChangeReductionStatement`: the uniqueness of the value of `Δ_III₂`
  (`DeltaIIITwoChoiceValueEqStatement`) and the cocycle property and class of the cocycles of
  `Δ_III₂` (`DeltaIIITwoChoiceCocycleClassStatement`) imply `DeltaZeroChiDataChangeStatement`, the
  χ-data step of the proof of Theorem 3.7.A.
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Langlands–Shelstad, proof of Theorem 3.7.A (p. 28), χ-data step, by Lemmas 3.3.D and 3.5.A:
the uniqueness of the value of `Δ_III₂` at admissible choices
(`DeltaIIITwoChoiceValueEqStatement`) and the cocycle property and class of its cocycles
(`DeltaIIITwoChoiceCocycleClassStatement`) imply that `Δ_0` does not change when the χ-data are
replaced (`DeltaZeroChiDataChangeStatement`). -/
def DeltaZeroChiDataChangeReductionStatement : Prop :=
  DeltaIIITwoChoiceValueEqStatement.{u} → DeltaIIITwoChoiceCocycleClassStatement.{u} →
    DeltaZeroChiDataChangeStatement.{u}

end Langlands.Endoscopy.TransferFactor
