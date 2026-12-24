import Langlands.Endoscopy.GeometricTransfer.ChamberDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Shrinking multipliers on smooth chamber extensions -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RayJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cutoffs on balls of radius `t`. The powers bounding the cost of differentiation
are allowed to depend on the order. -/
structure Shrinking (χ : ℝ → E → ℂ) (loss : ℕ → ℕ) : Prop where
  smooth : ∀ t > 0, ContDiff ℝ ∞ (χ t)
  one : ∀ t > 0, ∀ᶠ x in 𝓝 0, χ t x = 1
  off : ∀ t > 0, ∀ x, t < ‖x‖ → χ t x = 0
  growth : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : E,
    ‖iteratedFDeriv ℝ i (χ t) x‖ ≤ B * (t ^ loss i)⁻¹

def cutoffOrder (loss : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun i => n - i + loss i

theorem cutoffOrder_id (n : ℕ) : cutoffOrder id n = n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact (Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).le
  · simpa [cutoffOrder] using (Finset.le_sup (f := fun i => n - i + id i)
      (show 0 ∈ Finset.range (n + 1) by simp))

namespace Shrinking
variable {χ : ℝ → E → ℂ} {loss : ℕ → ℕ} {f : E → ℂ} {n m : ℕ}
  (hχ : Shrinking χ loss) (hf : ContDiffAt ℝ ∞ f 0) (flat : FlatThrough f m)
  (hm : cutoffOrder loss n ≤ m)

include hχ hf flat hm in
private theorem summand (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : E, ‖x‖ ≤ t →
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (χ t) x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖ ≤
        C * t := by
  have hle : n - i + loss i ≤ m :=
    (Finset.le_sup (f := fun j => n - j + loss j) hi).trans hm
  obtain ⟨B, hB, hb⟩ := hχ.growth i
  obtain ⟨M, hM, hbound⟩ := flat.bound_ball hf (n - i) (loss i + 1) (by omega)
  refine ⟨(n.choose i : ℝ) * B * M, ?_⟩
  filter_upwards [hb, hbound, self_mem_nhdsWithin] with t ht htx hpos x hx
  change 0 < t at hpos
  calc
    _ ≤ (n.choose i : ℝ) * (B * (t ^ loss i)⁻¹) * (M * t ^ (loss i + 1)) := by
      gcongr
      · exact ht x
      · exact htx x hx
    _ = _ := by
      rw [pow_succ]
      field_simp

include hχ hf flat hm in
theorem small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : E, ‖iteratedFDeriv ℝ n (fun y => χ t y * f y) x‖ < ε := by
  classical
  choose! C hC using hχ.summand hf flat hm
  have hall := (eventually_all_finset _).mpr hC
  have hlim : Tendsto (fun t : ℝ => (∑ i ∈ Finset.range (n + 1), C i) * t)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑ i ∈ Finset.range (n + 1), C i)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))
  obtain ⟨U, hu, hfu⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨δ, hδ, hbu⟩ := Metric.mem_nhds_iff.mp hu
  have hd := hfu.mono hbu
  filter_upwards [hall, hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht hsmall hpos hδt x
  change 0 < t at hpos
  by_cases hx : ‖x‖ ≤ t
  · have hx' : x ∈ ball (0 : E) δ := by simpa using lt_of_le_of_lt hx hδt
    have hmul := norm_iteratedFDerivWithin_mul_le
      ((hχ.smooth t hpos).of_le (m := (n : ℕ∞ω)) (by simp)).contDiffOn hd
      isOpen_ball.uniqueDiffOn hx' (n := n) le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx'] at hmul
    refine lt_of_le_of_lt (hmul.trans ?_) hsmall
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => ht i hi x hx
  · have he : (fun y => χ t y * f y) =ᶠ[𝓝 x] (0 : E → ℂ) := by
      filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
      simp [hχ.off t hpos y hy]
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using hε

end Shrinking
end Langlands.Endoscopy.GeometricTransfer.RayJet
