import Langlands.Representation.CuspidalInduction.Reflection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A ray can cross a wall obliquely. Use its actual point of departure
to test the support. Only the normal vector is reflected. This avoids
moving either endpoint of an already known segment in the support. -/
noncomputable section
namespace CuspidalInduction
open scoped RealInnerProductSpace
universe u v w
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem linear_flip {U W : Submodule ℝ E} (f : E ≃ₗ[ℝ] E)
    (iso : ∀ a, ‖f a‖ = ‖a‖) (le : U ≤ W)
    (dim : Module.finrank ℝ U + 1 = Module.finrank ℝ W)
    (fixed : ∀ a ∈ U, f a = a) {y v : E}
    (hy : y ∈ W) (hz : f y ∈ W) (ne : f y ≠ y)
    (hv : v ∈ W) (ortho : ∀ a ∈ U, ⟪v,a⟫ = 0) : f v = -v := by
  by_cases zero : v = 0
  · simp [zero]
  let V := Submodule.span ℝ ({v} : Set E)
  have out : v ∉ U := fun h => zero (inner_self_eq_zero.mp (ortho v h))
  have lt : U < U ⊔ V := lt_of_le_not_ge le_sup_left
    (fun h => out (h (Submodule.mem_sup_right (show v ∈ V from
      Submodule.subset_span (Set.mem_singleton _)))))
  have eq : U ⊔ V = W := Submodule.eq_of_le_of_finrank_le
    (sup_le le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)))
    (dim.ge.trans (Submodule.finrank_lt_finrank_of_lt lt))
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show y ∈ U ⊔ V from eq.symm ▸ hy)
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [map_add,fixed _ ha,map_smul] at hz ne
  have rn : r ≠ 0 := by intro h; simp [h] at ne
  have inW : f v ∈ W := by
    have h := W.smul_mem r⁻¹ (W.sub_mem hz (le ha))
    simpa [inv_smul_smul₀ rn] using h
  have side : f v ∈ Submodule.span ℝ (U : Set E) ⊔ Submodule.span ℝ ({v} : Set E) := by
    rw [Submodule.span_eq]
    exact eq.symm ▸ inW
  have distEq : ∀ a ∈ (U : Set E), dist (f v) a = dist v a := by
    intro b hb
    rw [dist_eq_norm,dist_eq_norm,← iso (v-b),map_sub,fixed _ hb]
  exact (normal_pair side (iso v) ortho distEq).resolve_left fun e => ne (by rw [e])

theorem affine_flip (f : E ≃ₗ[ℝ] E) (iso : ∀ a, ‖f a‖ = ‖a‖)
    {S H : Set E} {x y z v : E} (wall : S ⊆ H)
    (dim : Module.finrank ℝ (vectorSpan ℝ S) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    (hx : x ∈ S) (hy : y ∈ H) (hz : z ∈ affineSpan ℝ H)
    (ne : z ≠ y) (image : f (y-x) = z-x)
    (fixed : ∀ a ∈ S, f (a-x) = a-x)
    (hv : v ∈ vectorSpan ℝ H) (ortho : ∀ a ∈ S, ⟪v,a-x⟫ = 0) : f v = -v := by
  apply linear_flip f iso (vectorSpan_mono ℝ wall) dim _
    (show y-x ∈ vectorSpan ℝ H from vsub_mem_vectorSpan ℝ hy (wall hx))
    _ (fun e => ne (sub_left_inj.mp (image.symm.trans e))) hv
  · intro a ha
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx] at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨b,hb,rfl⟩ := h; exact ortho b hb
    | zero => simp
    | add _ _ _ _ h k => simp [inner_add_right,h,k]
    | smul _ _ _ h => simp [real_inner_smul_right,h]
  · intro a ha
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx] at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨b,hb,rfl⟩ := h; exact fixed b hb
    | zero => simp
    | add _ _ _ _ h k => rw [map_add,h,k]
    | smul _ _ _ h => rw [map_smul,h]
  · rw [image]
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz (subset_affineSpan ℝ _ (wall hx))

end CuspidalInduction
