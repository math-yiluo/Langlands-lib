import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointSpan

/-! # Splitting a test over a finite-dimensional trace image -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b p q

theorem jointSpan : JointSpanStatement.{a,b,p,q} := by
  intro E _ _ I J _ A _ _ _ _ _ test table W B h
  let R : Submodule ℂ E := Submodule.span ℂ
    {f | ∃ i, ∃ b ∈ B i, test i b = f ∧ (b ∈ W i ∨ table i b = 0)}
  change R = ⊤
  apply top_unique
  rw [← h]
  refine Submodule.span_le.mpr ?_
  rintro f ⟨i, x, hx, rfl⟩
  let U := Submodule.span ℂ (W i)
  let V := U.map (table i).toLinearMap
  have hV : IsClosed (V : Set (J → ℂ)) := V.closed_of_finiteDimensional
  have hv : table i x ∈ V :=
    closure_minimal (s := (U : Set (A i))) (t := table i ⁻¹' (V : Set (J → ℂ)))
      (fun z hz => ⟨z, hz, rfl⟩) (hV.preimage (table i).continuous) hx
  obtain ⟨y, hy, hxy⟩ := hv
  have hinc : U ≤ R.comap (test i) := by
    refine Submodule.span_le.mpr fun z hz => ?_
    exact Submodule.subset_span ⟨i, z, subset_closure (Submodule.subset_span hz), rfl, Or.inl hz⟩
  have hk : x - y ∈ B i := U.topologicalClosure.sub_mem hx (U.le_topologicalClosure hy)
  have he : table i (x - y) = 0 := by
    change table i y = table i x at hxy
    rw [map_sub, hxy, sub_self]
  have hr : test i (x - y) ∈ R := Submodule.subset_span ⟨i, x - y, hk, rfl, Or.inr he⟩
  rw [map_sub] at hr
  exact (R.sub_mem_iff_left (hinc hy)).mp hr

end Langlands.Endoscopy.GlobalPacket.Exhaustion
