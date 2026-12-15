import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceWeightsProof
import Langlands.BaseChange.Unitary.SimilitudeSphericalWeightSeparationProof
import Langlands.BaseChange.Unitary.SimilitudeTraceReplacementAssembly

/-! # Spherical trace replacement for unramified similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary
universe u v z w a b r uI uJ uV uW

/-- Equality of sums of traces on the regular elementary pairs implies equality on
every spherical Satake norm pair. -/
theorem unramifiedSimilitudeSphericalTraceReplacement
    {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeSphericalTraceReplacement.{u, v, z, w, a, b, r, uI, uJ, uV, uW} D :=
  unramifiedSimilitudeSphericalTraceReplacement_of D
    (unramifiedSimilitudeElementaryTraceWeights D)
    (unramifiedSimilitudeSphericalWeightSeparation D)

end Langlands.BaseChange.Unitary
