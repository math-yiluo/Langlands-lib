import Langlands.BaseChange.Unitary.SimilitudeBlockGramProof
import Langlands.BaseChange.Unitary.SimilitudeRegularLeviFibreProof

/-! # Regular Levi fibre reduction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Inclusion of the two Levis gives the ordinary and twisted rational-fibre
correspondences at a regular element chosen in a minimal proper Levi. -/
theorem similitudeRegularLeviFibreReduction
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) :
    SimilitudeRegularLeviFibreReduction E :=
  similitudeRegularLeviFibreReductionOfInputs E
    E.base.similitudeBlockGramRealization E.upper.similitudeBlockGramRealization

end Langlands.BaseChange.Unitary
