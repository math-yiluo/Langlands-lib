import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceWeightsProof
import Langlands.BaseChange.Unitary.SimilitudeSphericalWeightSeparationProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedSeparationAssembly

/-! # Twisted spherical separation for cyclic base change of similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Twisted separation for the full group and the extended standard Levis. -/
theorem unramifiedSimilitudeTwistedSphericalSeparation
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeTwistedSphericalSeparation D :=
  unramifiedSimilitudeTwistedSphericalSeparation_of D
    (unramifiedSimilitudeElementaryTraceWeights D)
    (unramifiedSimilitudeSphericalWeightSeparation D)

end Langlands.BaseChange.Unitary
