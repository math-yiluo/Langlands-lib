import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.Unitary.SimilitudeStandardLeviHaar

/-! # Inputs for regular Levi sum descent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Compatible ambient fibre measures and two-sided Levi Haar measures suffice
for the stable-sum form of orbital descent. -/
def SimilitudeRegularLeviSumDescentOfInputs
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) : Prop :=
  SimilitudeRegularFibreNormalization E →
  UnramifiedSimilitudeStandardLeviHaarUnimodular E →
  SimilitudeRegularLeviSumDescent E

end Langlands.BaseChange.Unitary
