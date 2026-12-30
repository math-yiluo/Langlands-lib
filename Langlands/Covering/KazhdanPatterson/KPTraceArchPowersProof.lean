import Langlands.Covering.KazhdanPatterson.KPTraceBlockStep

/-! # Matched archimedean convolution powers -/

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

theorem kpTraceArchPowers : KPTraceArchPowersStatement :=
  kpTraceArchPowers_of_blockStep fun k _ c => realSpinBlockStep (k := k) c

end Langlands.KazhdanPatterson
