import Langlands.Analysis.CauchyTailGram
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Weighted estimates for a contraction between spectral families -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace Langlands.Analysis

variable {I J W : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup W] [NormedSpace ℂ W]
local notation "L" => Fintype.linearCombination ℂ

/-- The map taking a coefficient vector to a family of tails is contractive.
Only spectral values strictly below a threshold may contribute at that threshold. -/
def HasThresholdContraction (w : J → I → W) (s : I → ℝ) (q : J → ℝ) : Prop :=
  (∀ x : I → ℂ, ∑ j, ‖L (w j) x‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2) ∧
    ∀ j i, w j i ≠ 0 → s i < q j

namespace HasThresholdContraction

variable {w : J → I → W} {s : I → ℝ} {q : J → ℝ}

private def layer (a z t : ℝ) : ℝ := (Ioc 0 a).indicator (fun _ => z) t

private theorem layer_integrable (a z : ℝ) : Integrable (layer a z) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem integral_layers (a z : I → ℝ) :
    (∫ t, ∑ i, layer (a i) (z i) t) = ∑ i, max (a i) 0 * z i := by
  rw [integral_finsetSum _ fun i _ => layer_integrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold layer
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, smul_eq_mul]

/-- A row of weight at least `t` only sees columns with weight at least `t`.
Integrating the resulting contractions gives a weighted inequality. -/
theorem weighted_le (hc : ∀ x : I → ℂ, ∑ j, ‖L (w j) x‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2)
    {a : I → ℝ} {b : J → ℝ} (hab : ∀ j i, w j i ≠ 0 → b j ≤ a i) (x : I → ℂ) :
    ∑ j, max (b j) 0 * ‖L (w j) x‖ ^ 2 ≤ ∑ i, max (a i) 0 * ‖x i‖ ^ 2 := by
  rw [← integral_layers b (fun j => ‖L (w j) x‖ ^ 2), ← integral_layers a (fun i => ‖x i‖ ^ 2)]
  apply integral_mono (integrable_finsetSum _ fun _ _ => layer_integrable _ _)
    (integrable_finsetSum _ fun _ _ => layer_integrable _ _)
  intro t
  let y (i : I) := (Ioc 0 (a i)).indicator (fun _ => x i) t
  refine le_trans ?_ ((hc y).trans ?_)
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases ht : t ∈ Ioc 0 (b j)
    · have he : L (w j) y = L (w j) x := by
        simp only [Fintype.linearCombination_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hw : w j i = 0
        · rw [hw, smul_zero, smul_zero]
        have hi : t ∈ Ioc 0 (a i) := ⟨ht.1, ht.2.trans (hab j i hw)⟩
        simp only [y, indicator_of_mem hi]
      rw [layer, indicator_of_mem ht, he]
    rw [layer, indicator_of_notMem ht]
    exact sq_nonneg _
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases ht : t ∈ Ioc 0 (a i) <;> simp [layer, y, ht]

/-- The spectral weight decreases strictly on nonzero inputs. The assertion does
not require an upper bound on the thresholds or a uniform spectral gap. -/
theorem weighted_lt (h : HasThresholdContraction w s q) {R : ℝ} (hR : ∀ i, s i < R)
    {x : I → ℂ} (hx : x ≠ 0) :
    ∑ j, (R - q j) * ‖L (w j) x‖ ^ 2 < ∑ i, (R - s i) * ‖x i‖ ^ 2 := by
  classical
  have hex (i : I) : ∃ a : ℝ, 0 ≤ a ∧ a < R - s i ∧ ∀ j, w j i ≠ 0 → R - q j ≤ a := by
    let u := insert 0 ((Finset.univ.filter fun j => w j i ≠ 0).image fun j => R - q j)
    have hu : 0 ∈ u := Finset.mem_insert_self _ _
    refine ⟨u.max' ⟨0, hu⟩, Finset.le_max' _ _ hu, ?_, fun j hj => Finset.le_max' _ _ ?_⟩
    · have hm := u.max'_mem ⟨0, hu⟩
      rcases Finset.mem_insert.mp hm with he | hm
      · rw [he]; exact sub_pos.mpr (hR i)
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
      rw [← he]
      exact sub_lt_sub_left (h.2 j i (Finset.mem_filter.mp hj).2) R
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
  choose a ha haR haq using hex
  have hb := weighted_le h.1 (a := a) (b := fun j => R - q j) (fun j i => haq i j) x
  refine lt_of_le_of_lt (le_trans ?_ hb) ?_
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩
    · rw [max_eq_left (ha k)]; exact (haR k).le
    · rw [max_eq_left (ha i)]; exact haR i

end HasThresholdContraction
end Langlands.Analysis
