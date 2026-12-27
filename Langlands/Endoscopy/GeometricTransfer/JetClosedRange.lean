import Langlands.Endoscopy.GeometricTransfer.JetLifts

/-! # Realizing coefficients by matching finite orders -/

noncomputable section
open Filter Set Topology TopologicalSpace
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetLifts

variable {E I : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

/-- A jet map admits arbitrarily small representatives for jets that vanish on
sufficiently many coordinates, with the coordinates uniform in the original test. -/
def SmallRepresentatives (T : E →L[ℂ] (I → ℂ)) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ s : Finset I, ∀ x, (∀ i ∈ s, T x i = 0) →
    ∃ y ∈ U, T y = T x

variable {T : E →L[ℂ] (I → ℂ)}

/-- Matching on each finite set is enough for membership in the closure. -/
theorem mem_closure_of_finite {z : I → ℂ}
    (h : ∀ s : Finset I, ∃ x, ∀ i ∈ s, T x i = z i) : z ∈ closure (Set.range T) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  rw [nhds_pi, Filter.mem_pi, exists_finite_iff_finset] at hV
  obtain ⟨s, W, hW, hw⟩ := hV
  obtain ⟨x, hx⟩ := h s
  refine ⟨T x, hw ?_, x, rfl⟩
  intro i hi
  rw [hx i hi]
  exact mem_of_mem_nhds (hW i)

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E] [CompleteSpace E]

/-- Apply the quotient completeness argument to the actual image of the jet map. -/
theorem SmallRepresentatives.closed (h : SmallRepresentatives T) : IsClosed (Set.range T) := by
  have hl : SmallLifts T.rangeRestrict T.range.subtypeL := by
    intro U hU
    obtain ⟨s, hs⟩ := h U hU
    refine ⟨s, fun x hx => ?_⟩
    obtain ⟨y, hy, he⟩ := hs x hx
    exact ⟨y, hy, Subtype.ext he⟩
  have hc := hl.closed T.toLinearMap.surjective_rangeRestrict
  change IsClosed (Set.range (Subtype.val : T.range → (I → ℂ))) at hc
  rw [Subtype.range_coe] at hc
  exact hc

theorem SmallRepresentatives.realize (h : SmallRepresentatives T) {z : I → ℂ}
    (hz : ∀ s : Finset I, ∃ x, ∀ i ∈ s, T x i = z i) : ∃ x, T x = z := by
  have hc := mem_closure_of_finite hz
  rw [h.closed.closure_eq] at hc
  exact hc

/-- The order function need not have finite fibers. -/
theorem SmallRepresentatives.realize_orders (h : SmallRepresentatives T) (order : I → ℕ)
    {z : I → ℂ} (hz : ∀ n, ∃ x, ∀ i, order i ≤ n → T x i = z i) : ∃ x, T x = z := by
  apply h.realize
  intro s
  obtain ⟨x, hx⟩ := hz (s.sup order)
  exact ⟨x, fun i hi => hx i (Finset.le_sup hi)⟩

end Langlands.Endoscopy.GeometricTransfer.JetLifts
