import Langlands.BaseChange.Unitary.SimilitudeBlockGramRealization
import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison

/-! # Gram realization input for regular Levi fibre reduction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The two block Gram realization statements suffice for the regular Levi
fibre reduction. -/
def SimilitudeRegularLeviFibreReductionOfInputs
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) : Prop :=
  E.base.SimilitudeBlockGramRealization →
  E.upper.SimilitudeBlockGramRealization →
  SimilitudeRegularLeviFibreReduction E

end Langlands.BaseChange.Unitary
