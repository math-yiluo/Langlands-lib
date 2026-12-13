import Langlands.BaseChange.Unitary.SimilitudeRegularLeviSumProof
import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof
import Langlands.BaseChange.Unitary.SimilitudeStandardLeviHaarProof

/-! # Descent of regular stable sums to the Levi -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The two regular stable sums descend with a common relative discriminant
and the centralizer measures obtained by inclusion of the Levis. -/
theorem similitudeRegularLeviSumDescent
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n) :
    SimilitudeRegularLeviSumDescent E :=
  similitudeRegularLeviSumDescentOfInputs E (similitudeRegularFibreNormalization E)
    (unramifiedSimilitudeStandardLeviHaarUnimodular E)

end Langlands.BaseChange.Unitary
