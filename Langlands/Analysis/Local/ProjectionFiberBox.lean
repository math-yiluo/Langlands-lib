import Langlands.Analysis.Local.ProjectionFiberTest

/-! # Fiber masses for boxes with translated slices -/

noncomputable section

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {C G K : Type*} [Group C] [Group G] [Group K]
  [MeasurableSpace C] [MeasurableSpace G] [MeasurableSpace K]
  {i : K →* C} {p : C →* G} {s : Set C} {t : Set G} {W : Set K}

/-- Every point of the target set has a lift with the prescribed kernel slice. -/
structure FiberBox (i : K →* C) (p : C →* G) (s : Set C) (t : Set G) (W : Set K) : Prop where
  source : MeasurableSet s
  target : MeasurableSet t
  maps : Set.MapsTo p s t
  lift : ∀ y ∈ t, ∃ x, p x = y ∧ ∀ k, i k * x ∈ s ↔ k ∈ W

namespace FiberBox

variable [MeasurableMul K] {dk : Measure K} [dk.IsMulRightInvariant]

/-- Changing the lift translates the prescribed slice on the right. -/
theorem mass (h : FiberBox i p s t W) (hex : i.range = p.ker) (dk : Measure K)
    [dk.IsMulRightInvariant] (x : C) :
    dk {k | i k * x ∈ s} = t.indicator (fun _ => dk W) (p x) := by
  by_cases hx : p x ∈ t
  · rw [Set.indicator_of_mem hx]
    obtain ⟨z, hz, hs⟩ := h.lift (p x) hx
    have hxz : x * z⁻¹ ∈ i.range := by
      rw [hex, MonoidHom.mem_ker, map_mul, map_inv, hz, mul_inv_cancel]
    obtain ⟨a, ha⟩ := hxz
    have heq : {k | i k * x ∈ s} = (fun k => k * a) ⁻¹' W := by
      ext k
      change i k * x ∈ s ↔ k * a ∈ W
      rw [← hs, map_mul, ha, mul_assoc, inv_mul_cancel_right]
    rw [heq, measure_preimage_mul_right]
  · rw [Set.indicator_of_notMem hx]
    have heq : {k | i k * x ∈ s} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro k hk
      have hk' : p (i k * x) ∈ t := h.maps hk
      have hki : p (i k) = 1 := MonoidHom.mem_ker.mp (hex ▸ (show i k ∈ i.range from ⟨k, rfl⟩))
      rw [map_mul, hki, one_mul] at hk'
      exact hx hk'
    rw [heq, measure_empty]

theorem measure_eq [MeasurableMul C] (h : FiberBox i p s t W) (hex : i.range = p.ker)
    (hi : Measurable i) {dc : Measure C} {dg : Measure G}
    (ha : ∀ f, Measurable f → ∃ A, FiberAverage i p dk f A ∧
      (∫⁻ y, A y ∂dg) = ∫⁻ x, f x ∂dc) : dc s = dk W * dg t := by
  obtain ⟨A, hA, he⟩ := ha (s.indicator (fun _ => 1)) (measurable_const.indicator h.source)
  have heq : A = t.indicator (fun _ => dk W) := by
    funext y
    by_cases hy : y ∈ Set.range p
    · obtain ⟨x, rfl⟩ := hy
      rw [hA.onMap, lintegral_indicator_const_comp (hi.mul_const x) h.source, one_mul]
      exact h.mass hex dk x
    · have hyt : y ∉ t := by
        intro ht
        obtain ⟨x, hx, -⟩ := h.lift y ht
        exact hy ⟨x, hx⟩
      rw [hA.off y hy, Set.indicator_of_notMem hyt]
  rw [heq, lintegral_indicator_const h.target, lintegral_indicator_const h.source, one_mul] at he
  exact he.symm

theorem fiberTest [TopologicalSpace C] [TopologicalSpace G]
    [IsTopologicalGroup C] [IsTopologicalGroup G] {L : Subgroup C} {H : Subgroup G}
    {q : OpenProjection L H} (h : FiberBox i q.hom s t W) (hex : i.range = q.hom.ker)
    (dk : Measure K) [dk.IsMulRightInvariant] : q.FiberTest i dk s t (dk W) := by
  refine ⟨h.source, h.target, fun y hy => ?_, fun x => h.mass hex dk x.val⟩
  obtain ⟨x, hx, -⟩ := h.lift y.val hy
  exact ⟨x, hx⟩

end FiberBox
end Langlands.QuotientIntegration
