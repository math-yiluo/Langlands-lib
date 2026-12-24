import Langlands.Endoscopy.TransferFactor.WeilSplittingChange
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealization

/-! # The splitting step of LS Theorem 3.7.A from named inputs (statement)

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), Theorem 3.7.A
and the remark after its proof, for quasi-split `G` and the data of `Weil.IsQuasiSplitTransferData`:
`Weil.DeltaZeroSplittingChangeConditionalStatement` says that
`Weil.DeltaZeroSplittingChangeStatement` (`Δ_0` does not depend on `s_T`, the Borel subgroups and
the Γ-splittings for a fixed embedding) follows from five named inputs:

* `Weil.DeltaIIITwoChoiceValueEqStatement` (LS §3.5: every value of `Δ_III₂` for the data of an
  admissible choice is the factor `deltaIIITwo`);
* `Weil.DeltaIIITwoChoiceCocycleClassStatement` (LS §2.5–§2.6, §3.5: the functions `a` of the
  data of an admissible choice are 1-cocycles and differ by coboundaries);
* `Weil.DeltaIIITwoChoiceTitsStatement` (LS §2.1, §2.6: reducedness and simple dual Tits
  representatives for the Γ-splittings of admissible choices);
* `Cover.PinnedDualGroup.SplittingConjugacyStatement` (LS §2.6.1: pinned dual groups with a
  common pinned Weil section are related by a transport commuting with the section);
* `Weil.RegularChoiceSplittingRealizationStatement` (LS §2.6: for strongly regular `γ_G`, the
  Γ-splittings of admissible choices are pinnings of pinned dual groups with pinned Weil
  sections).

The file states this implication and proves nothing.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad Theorem 3.7.A, splitting step (remark after the proof; (2.6.1), (2.6.2)),
from named inputs: the value uniqueness of `Δ_III₂`, the cocycle class of `a`, the simple dual
Tits representatives of the Γ-splittings of admissible choices, the conjugacy of Γ-splittings of
pinned dual groups and the realization of the Γ-splittings of admissible choices (for strongly
regular `γ_G`) as pinnings of pinned dual groups together imply
`Weil.DeltaZeroSplittingChangeStatement`. -/
def DeltaZeroSplittingChangeConditionalStatement : Prop :=
  DeltaIIITwoChoiceValueEqStatement.{u} → DeltaIIITwoChoiceCocycleClassStatement.{u} →
    DeltaIIITwoChoiceTitsStatement.{u} →
    Cover.PinnedDualGroup.SplittingConjugacyStatement.{u, u, u} →
    RegularChoiceSplittingRealizationStatement.{u} → DeltaZeroSplittingChangeStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
