import Langlands.Covering.KazhdanPatterson.KPTraceComparisonReduction
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersProof

/-! # The spectral comparison at a finite set of finite places -/

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

/-- Flicker–Kazhdan (20.1) with the prescribed local Haar measures. -/
theorem kpTraceComparison : KPTraceComparisonStatement :=
  KPTraceTransferInputs.comparison ⟨kpSphericalOrbitalTransfer, kpTraceArchPowers⟩

end Langlands.KazhdanPatterson
