import Langlands.Endoscopy.GlobalPacket.Exhaustion.UniformRange
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductTraceProof

/-! # Local range bounds give a finite span of elementary output vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open InnerProductSpace
open scoped InnerProductSpace Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w a

open UnitaryFactors.Product in
theorem uniformRange : UniformRangeStatement.{w,a} := by
  intro G I _ _ P R T M hm
  let : ∀ i : T, FiniteDimensional ℂ (M i) := fun i => hm i i.property
  choose n u hu using fun i : T => range_expansion (M i)
  let U := fun d => R.vec (assemble u d)
  let K := Submodule.span ℂ (Set.range U)
  have hK : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range U)
  refine ⟨K, hK, ?_⟩
  intro A _ _ _ D W hW b hb y
  refine closure_minimal (s := (Submodule.span ℂ W : Set A)) (t := {c | D c y ∈ K}) ?_
    (K.closed_of_finiteDimensional.preimage (D.continuous.clm_apply continuous_const)) hb
  intro c hc
  change D c y ∈ K
  change c ∈ Submodule.span ℂ W at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨L, h, hr, hp⟩ := hW c hc
    by_cases hz : ∃ i, L i = 0
    · rw [(productTrace R (D c) L h).1 hz, zero_apply]
      exact K.zero_mem
    choose v he _ using fun i : T => hu i (L i) (hr i i.property)
    have proj : ∀ i ∉ T, ∀ x, L i x = ⟪P.unit i, x⟫_ℂ • P.unit i :=
      fun i hi => (hp i hi).resolve_left (fun e => hz ⟨i,e⟩)
    rw [R.eq_sum_rankOne h u v he proj, sum_apply]
    refine K.sum_mem fun d _ => ?_
    rw [rankOne_apply]
    exact K.smul_mem _ (Submodule.subset_span (Set.mem_range_self d))
  | zero => rw [map_zero, zero_apply]; exact K.zero_mem
  | add _ _ _ _ h k => rw [map_add, add_apply]; exact K.add_mem h k
  | smul z _ _ h => rw [map_smul, smul_apply]; exact K.smul_mem z h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
