import Langlands.Global.ShellDeviation
import Langlands.Global.ValuationShellProof
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Absolute convergence from first-order lower bounds -/

noncomputable section

open Filter Topology
open scoped Classical

namespace Langlands.Global.IdealCount

universe u v

variable {W : Type u} [Fintype W]

private theorem first_mass (q : W → ℝ) (i : W) :
    shellMass q (firstOrder i) = q i * shellMass q 0 := by
  simp only [shellMass, Finset.prod_mul_distrib, Pi.zero_apply, pow_zero,
    one_mul]
  congr 1
  rw [← Fintype.prod_ite_eq' i q]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [firstOrder, h]

private theorem zero_mass_lower (q : W → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1 / 2) :
    1 - ∑ i, q i ≤ shellMass q 0 := by
  simp only [shellMass, Pi.zero_apply, pow_zero, one_mul]
  suffices ∀ s : Finset W, 1 - ∑ i ∈ s, q i ≤ ∏ i ∈ s, (1 - q i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hi' : 0 ≤ 1 - q i := by linarith [hq' i]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hi')
    nlinarith [mul_nonneg (hq i) (Finset.sum_nonneg (s := s) fun j _ => hq j)]

private theorem first_shells_le_tsum (f : (W → ℕ) → ℝ) (hf : ∀ b, 0 ≤ f b) (hs : Summable f) :
    f 0 + ∑ i, f (firstOrder i) ≤ ∑' b, f b := by
  have hinj : Function.Injective (firstOrder (W := W)) := by
    intro i j h
    by_contra hne
    have := congrFun h i
    simp [firstOrder, hne] at this
  have hz : (0 : W → ℕ) ∉ Finset.univ.image firstOrder := by
    intro h
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
    have := congrFun he i
    simp [firstOrder] at this
  have h := hs.sum_le_tsum (insert 0 (Finset.univ.image firstOrder)) (fun b _ => hf b)
  rwa [Finset.sum_insert hz, Finset.sum_image hinj.injOn] at h

private theorem common_mass_lower (q : W → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1 / 2)
    (B t : ℝ) (hB : (Fintype.card W : ℝ) ≤ B) (ht : 0 ≤ t)
    (H : (W → ℕ) → ℝ) (hz : 1 ≤ H 0)
    (hfirst : ∀ i, q i ≤ t ∧ q i * (1 - H (firstOrder i)) ≤ t ^ 2) :
    1 - (B ^ 2 + B) * t ^ 2 ≤ min (H 0) 1 * shellMass q 0 +
      ∑ i, min (H (firstOrder i)) 1 * shellMass q (firstOrder i) := by
  let P := shellMass q 0
  have hp0 : 0 ≤ P := Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hq i) _) (by linarith [hq' i])
  have hp1 : P ≤ 1 := by
    simp only [P, shellMass, Pi.zero_apply, pow_zero, one_mul]
    exact Finset.prod_le_one₀ (fun i _ => by linarith [hq' i]) (fun i _ => sub_le_self _ (hq i))
  have hi (i : W) : q i * P - t ^ 2 ≤ min (H (firstOrder i)) 1 * shellMass q (firstOrder i) := by
    have hh : q i * (1 - min (H (firstOrder i)) 1) ≤ t ^ 2 := by
      rcases le_total (H (firstOrder i)) 1 with h | h
      · rw [min_eq_left h]
        exact (hfirst i).2
      · rw [min_eq_right h, sub_self, mul_zero]
        exact sq_nonneg t
    have hh' := (mul_le_mul_of_nonneg_right hh hp0).trans
      (mul_le_of_le_one_right (sq_nonneg t) hp1)
    rw [first_mass]
    change q i * P - t ^ 2 ≤ min _ _ * (q i * P)
    linarith only [hh']
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  rw [min_eq_right hz, one_mul]
  refine le_trans ?_ (add_le_add_right hs _)
  have hu : (∑ i, q i) ≤ B * t := calc
    _ ≤ ∑ _ : W, t := Finset.sum_le_sum fun i _ => (hfirst i).1
    _ = (Fintype.card W : ℝ) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB ht
  have hn : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq i
  have hsq := pow_le_pow_left₀ hn hu 2
  have hp : 1 - ∑ i, q i ≤ P := zero_mass_lower q hq hq'
  have hmul := mul_le_mul_of_nonneg_left hp hn
  have hb := mul_le_mul_of_nonneg_right hB (sq_nonneg t)
  change _ ≤ P + _
  linarith only [hsq, hp, hmul, hb]

private theorem local_deviation (q : W → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1 / 2)
    (B t : ℝ) (hB : (Fintype.card W : ℝ) ≤ B) (ht : 0 ≤ t)
    (H : (W → ℕ) → ℝ) (hn : ∀ b, 0 ≤ H b) (hz : 1 ≤ H 0)
    (hfirst : ∀ i, q i ≤ t ∧ q i * (1 - H (firstOrder i)) ≤ t ^ 2)
    (m : ℝ) (hm : HasSum (fun b => H b * shellMass q b) m) :
    (∑' b, ‖(H b - 1) * shellMass q b‖) ≤ m - 1 + 2 * (B ^ 2 + B) * t ^ 2 := by
  let f (b : W → ℕ) := min (H b) 1 * shellMass q b
  have hp (b : W → ℕ) : 0 ≤ shellMass q b := Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hq i) _) (by linarith [hq' i])
  have hf (b) : 0 ≤ f b := mul_nonneg (le_min (hn b) zero_le_one) (hp b)
  have total := (valuationShell q hq hq').1
  have hs : Summable f := Summable.of_nonneg_of_le hf
    (fun b => mul_le_of_le_one_left (hp b) (min_le_right _ _)) total.summable
  have hlow := (common_mass_lower q hq hq' B t hB ht H hz hfirst).trans
    (first_shells_le_tsum f hf hs)
  have he : HasSum (fun b => ‖(H b - 1) * shellMass q b‖) (m + 1 - 2 * ∑' b, f b) := by
    apply ((hm.add total).sub (hs.hasSum.mul_left 2)).congr_fun
    intro b
    simp only [f, norm_mul, Real.norm_of_nonneg (hp b), Real.norm_eq_abs]
    rcases le_total (H b) 1 with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [he.tsum_eq]
  linarith only [hlow]

private theorem mass_majorant {V : Type v} (m : V → ℝ) (M : ℝ) (hm : ∀ v, 0 < m v)
    (h : HasProd m M) (hne : M ≠ 0) :
    Summable (fun v => 2 * ‖Real.log (m v)‖) ∧
    ∀ᶠ v in cofinite, m v - 1 ≤ 2 * ‖Real.log (m v)‖ := by
  have hl : HasSum (fun v => Real.log (m v)) (Real.log M) := by
    unfold HasSum
    unfold HasProd at h
    exact (h.log hne).congr (fun s =>
      Real.log_prod fun v _ => (hm v).ne')
  refine ⟨hl.summable.norm.mul_left 2, ?_⟩
  have hlim : Tendsto m cofinite (𝓝 1) := by
    simpa only [Real.exp_zero, fun v => Real.exp_log (hm v)] using
      hl.summable.tendsto_cofinite_zero.rexp
  filter_upwards [hlim.eventually_le_const (show (1 : ℝ) < 2 by norm_num)] with v hv
  calc
    m v - 1 = m v * (1 - (m v)⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ (hm v).ne']
    _ ≤ m v * ‖Real.log (m v)‖ := mul_le_mul_of_nonneg_left
      ((Real.one_sub_inv_le_log_of_pos (hm v)).trans (le_abs_self _)) (hm v).le
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)

/-- A nonzero mass product and estimates through first order control all shell errors. -/
theorem shellDeviation : ShellDeviationStatement.{u,v} := by
  intro V W _ q H m t M hq hq' hcard hm hpos hprod hne ht hgood
  obtain ⟨B, hB⟩ := hcard
  obtain ⟨hs, hmaj⟩ := mass_majorant m M hpos hprod hne
  apply Summable.of_norm_bounded_eventually (hs.add (ht.mul_left (2 * ((B : ℝ) ^ 2 + B))))
  filter_upwards [hgood, hmaj] with v hv hmv
  obtain ⟨htv, hn, hz, hfirst⟩ := hv
  rw [Real.norm_of_nonneg (tsum_nonneg fun b => norm_nonneg _)]
  exact (local_deviation (q v) (hq v) (hq' v) B (t v) (by exact_mod_cast hB v)
    htv (H v) hn hz hfirst (m v) (hm v)).trans (add_le_add_left hmv _)

end Langlands.Global.IdealCount
