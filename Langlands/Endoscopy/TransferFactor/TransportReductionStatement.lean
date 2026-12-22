import Langlands.Endoscopy.TransferFactor.TransportSteps
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizer
import Langlands.Endoscopy.TransferFactor.DeltaIUniqueness
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness

/-! # The transport step of Langlands–Shelstad Theorem 3.7.A: the reduction (statement)

Langlands–Shelstad, *On the definition of transfer factors*, Theorem 3.7.A and its proof: `Δ_0`
does not change when the admissible embedding `T_H → T` is replaced by another one. This module
states that the transport step `DeltaZeroTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.RelativeSteps`) follows from six propositions of the Library:

* `ChoiceCentralizerLeTorusStatement`: for strongly regular `γ_G` and admissible choices, the
  centralizer of `γ_T` in `G(K)` lies in `T(K)` (module
  `Langlands.Endoscopy.TransferFactor.ChoiceCentralizer`);
* `DeltaIChoiceValueEqStatement`: every `Δ_I` value of admissible choices is the value of the
  function `deltaI` (module `Langlands.Endoscopy.TransferFactor.DeltaIUniqueness`);
* `DeltaIIITwoChoiceValueEqStatement`: every `Δ_III₂` value of admissible choices is the value of
  the function `deltaIIITwo` (module `Langlands.Endoscopy.TransferFactor.DeltaIIITwoUniqueness`);
* `EndoscopicCentralizerLeTorusStatement`, `DeltaZeroTorusTransportStatement` and
  `DeltaZeroAlongTransportStatement`: the three steps of the transport stated in the module
  `Langlands.Endoscopy.TransferFactor.TransportSteps`.

The module states the implication and does not prove it.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The reduction of the transport step of Langlands–Shelstad Theorem 3.7.A: the centralizer
bridge `ChoiceCentralizerLeTorusStatement`, the uniqueness of `Δ_I` values
(`DeltaIChoiceValueEqStatement`) and of `Δ_III₂` values (`DeltaIIITwoChoiceValueEqStatement`), and
the three transport steps `EndoscopicCentralizerLeTorusStatement`,
`DeltaZeroTorusTransportStatement` and `DeltaZeroAlongTransportStatement` together imply
`DeltaZeroTransportStatement`: for quasi-split `G`, strongly regular `γ_G` and two admissible
choices `c`, `c'` for `(γ_H, γ_G)`, the embedding data of `c'` carry admissible remaining choices
for which `Δ_0` equals `Δ_0` for `c`. -/
def DeltaZeroTransportReductionStatement : Prop :=
  ChoiceCentralizerLeTorusStatement.{u} → DeltaIChoiceValueEqStatement.{u} →
    DeltaIIITwoChoiceValueEqStatement.{u} → EndoscopicCentralizerLeTorusStatement.{u} →
      DeltaZeroTorusTransportStatement.{u} → DeltaZeroAlongTransportStatement.{u} →
        DeltaZeroTransportStatement.{u}

end Langlands.Endoscopy.TransferFactor
