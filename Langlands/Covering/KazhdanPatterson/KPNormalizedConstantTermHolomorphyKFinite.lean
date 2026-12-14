import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingKFiniteProof

namespace Langlands.KazhdanPatterson

universe u

/-- The normalized Borel constant term for compact-finite sections extends holomorphically
near each point of the closed positive chamber outside the hyperplanes `T_α`. -/
theorem kpNormalizedConstantTermHolomorphyKFinite :
    KPNormalizedConstantTermHolomorphyKFiniteStatement.{u} :=
  kpNormalizedConstantTermHolomorphyKFiniteStatement_of_inputs
    kpContinuedConstantTermKFinite kpNormalizedIntertwiningHolomorphyKFinite
    kpIntertwiningDivisorPairingKFinite

end Langlands.KazhdanPatterson
