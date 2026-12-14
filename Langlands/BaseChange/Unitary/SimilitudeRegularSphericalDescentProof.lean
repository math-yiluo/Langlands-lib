import Langlands.BaseChange.Unitary.SimilitudeRegularSphericalProof
import Langlands.BaseChange.Unitary.SimilitudeRegularFibreNormalizationProof
import Langlands.BaseChange.Unitary.SimilitudeRegularLeviFibreReductionProof
import Langlands.BaseChange.Unitary.SimilitudeRegularLeviSumDescentProof
import Langlands.BaseChange.Unitary.SimilitudeRegularLeviProductMatchingProof

/-! # Regular spherical descent in the field case -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Over a fixed local field, regular descent and elliptic norm matching in
all nonzero ranks imply regular matching for every spherical norm pair. -/
theorem similitudeRegularSphericalDescent
    {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] : SimilitudeRegularSphericalDescent (F := F) := by
  apply similitudeRegularSphericalDescentOfInputs (F := F)
  intro n hn E _hField
  exact ⟨similitudeRegularFibreNormalization E, similitudeRegularLeviFibreReduction E,
    similitudeRegularLeviSumDescent E, similitudeRegularLeviProductMatching E⟩

end Langlands.BaseChange.Unitary
