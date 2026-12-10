import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # A maximal zero face of a finite family of linear forms -/

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- For a cone cut out by finitely many inequalities, choose a point in the relative
interior of a maximal zero face of a given finite family of nonpositive forms.
Any form vanishing there is strictly negative in feasible directions that leave
that face. -/
def MaximalZeroPolyhedralFaceStatement : Prop :=
  ∀ (roots : Finset (Module.Dual ℝ V)) {ι : Type v} (I : Finset ι)
    (φ : ι → Module.Dual ℝ V), I.Nonempty →
    let C : Set V := {H | ∀ α ∈ roots, 0 ≤ α H}
    (∀ i ∈ I, ∀ H ∈ C, φ i H ≤ 0) →
    ∃ i ∈ I, ∃ H ∈ C, φ i H = 0 ∧
      (∀ α ∈ roots, 0 < α H ↔ ∃ Y ∈ C, φ i Y = 0 ∧ 0 < α Y) ∧
      ∀ j ∈ I, φ j H = 0 →
        ∀ T : V, (∀ α ∈ roots, α H = 0 → 0 ≤ α T) →
          (∃ α ∈ roots, α H = 0 ∧ 0 < α T) → φ j T < 0

set_option maxHeartbeats 600000 in
theorem exists_maximalZeroPolyhedralFace : MaximalZeroPolyhedralFaceStatement (V := V) := by
  classical
  intro roots ι I φ hI C hφ
  let active (i : ι) := roots.filter fun α => ∃ H ∈ C, φ i H = 0 ∧ 0 < α H
  have mem_active (i : ι) (α : Module.Dual ℝ V) :
      α ∈ active i ↔ α ∈ roots ∧ ∃ H ∈ C, φ i H = 0 ∧ 0 < α H :=
    Finset.mem_filter
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun j => (active j).card) hI
  have hex (α : active i) : ∃ H ∈ C, φ i H = 0 ∧ 0 < α.val H :=
    ((mem_active i α.val).mp α.property).2
  choose y hy using hex
  let H := ∑ α : active i, y α
  have hH : H ∈ C := by
    intro α hα
    rw [map_sum]
    exact Finset.sum_nonneg fun β _ => (hy β).1 α hα
  have hiH : φ i H = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun α _ => (hy α).2.1
  have hactive (α : Module.Dual ℝ V) (hα : α ∈ roots) : α ∈ active i ↔ 0 < α H := by
    refine ⟨fun h => ?_, fun h => (mem_active i α).mpr ⟨hα, H, hH, hiH, h⟩⟩
    rw [map_sum]
    exact Finset.sum_pos' (fun β _ => (hy β).1 α hα)
      ⟨⟨α, h⟩, Finset.mem_univ _, (hy ⟨α, h⟩).2.2⟩
  refine ⟨i, hi, H, hH, hiH, fun α hα =>
    (hactive α hα).symm.trans ((mem_active i α).trans (and_iff_right hα)), ?_⟩
  intro j hj hjH T hT hnew
  obtain ⟨β, hβ, hzβ, hposβ⟩ := hnew
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ∀ α ∈ roots, 0 < α H → 0 < α H + t * α T := by
    refine roots.finite_toSet.eventually_all.mpr fun α _ => ?_
    by_cases hpos : 0 < α H
    · have hcont : Continuous fun t : ℝ => α H + t * α T :=
        continuous_const.add (continuous_id.mul_const _)
      have hzero : α H + 0 * α T ∈ Set.Ioi (0 : ℝ) := by simpa using hpos
      exact (hcont.continuousAt.eventually (isOpen_Ioi.eventually_mem hzero)).mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ h => (hpos h).elim
  have hsmall' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ α ∈ roots, 0 < α H → 0 < α H + t * α T :=
    hsmall.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, htpos⟩ := (hsmall'.and self_mem_nhdsWithin).exists
  have htpos' : 0 < t := htpos
  have hshift : H + t • T ∈ C := by
    intro α hα
    rw [map_add, map_smul, smul_eq_mul]
    rcases (hH α hα).eq_or_lt with hz | hpos
    · rw [← hz, zero_add]
      exact mul_nonneg htpos'.le (hT α hα hz.symm)
    · exact (ht α hα hpos).le
  have hjshift : t * φ j T ≤ 0 := by
    simpa [map_add, map_smul, smul_eq_mul, hjH] using hφ j hj (H + t • T) hshift
  refine lt_of_le_of_ne (nonpos_of_mul_nonpos_right hjshift htpos') fun he => ?_
  have hjzero : φ j (H + t • T) = 0 := by simp [map_add, map_smul, hjH, he]
  have hsub : active i ⊆ active j := by
    intro α hα
    have hr := ((mem_active i α).mp hα).1
    exact (mem_active j α).mpr ⟨hr, H, hH, hjH, (hactive α hr).mp hα⟩
  have heq : active i = active j := Finset.eq_of_subset_of_card_le hsub (hmax j hj)
  have hβj : β ∈ active j := (mem_active j β).mpr ⟨hβ, H + t • T, hshift, hjzero, by
    simpa [map_add, map_smul, smul_eq_mul, hzβ] using mul_pos htpos' hposβ⟩
  exact (ne_of_gt ((hactive β hβ).mp (heq.symm ▸ hβj))) hzβ

end Langlands.Analysis
