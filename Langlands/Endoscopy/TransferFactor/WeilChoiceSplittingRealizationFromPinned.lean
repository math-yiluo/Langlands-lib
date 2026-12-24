import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealization
import Langlands.Endoscopy.TransferFactor.WeilCoherencePinned
import Langlands.Endoscopy.Cover.PinnedDualGroupConjugation

/-! # Pinned Weil sections on the pinned dual groups of admissible choices (statement)

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6. This
file states `Weil.ChoiceSplittingRealizationFromPinnedStatement`: two statements together give
`Weil.RegularChoiceSplittingRealizationStatement` (module
`TransferFactor.WeilSplittingTransportRealization`). They are
`Cover.PinnedDualGroup.PinnedConjugationStatement` (conjugations that preserve the splitting of a
pinned dual group are pinned automorphisms) and `Weil.DeltaIIITwoChoicePinnedStatement` (the
Γ-splittings of admissible choices are the splittings of pinned dual groups).

The file states and proves nothing else.
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad §2.6, quasi-split `G`, data of `Weil.IsQuasiSplitTransferData`, at
admissible choices with strongly regular `γ_G`. `Weil.DeltaIIITwoChoicePinnedStatement` gives
pinned dual groups whose splittings are the Γ-splittings of the choice. By
`Cover.PinnedDualGroup.PinnedConjugationStatement`, `s₀` and `sH` are pinned Weil sections for
these groups. Together the two statements give `Weil.RegularChoiceSplittingRealizationStatement`. -/
def ChoiceSplittingRealizationFromPinnedStatement : Prop :=
  Cover.PinnedDualGroup.PinnedConjugationStatement.{u, u, u} →
    DeltaIIITwoChoicePinnedStatement.{u} →
    RegularChoiceSplittingRealizationStatement.{u}

end Langlands.Endoscopy.TransferFactor.Weil
