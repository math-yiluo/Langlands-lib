import Langlands.Stabilization.Ordinary.Local.SL2Weight
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Evaluating the row heights and the split orbital integrand -/

open Matrix MeasureTheory Langlands.Endoscopy.Weighted
open scoped MatrixGroups

namespace Langlands.Stabilization.Ordinary.Local

universe u

private theorem intervalWeight (y : Bool → ℝ) (h : y false ≤ 0) (e : y true = 0) :
    arthurWeight volume y = -y false := by
  have hr : Set.range y = {y false, 0} := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      cases b <;> simp [e]
    · rintro (rfl | h0)
      · exact ⟨false, rfl⟩
      · exact ⟨true, e.trans (show a = 0 from h0).symm⟩
  rw [arthurWeight, hr, convexHull_pair, segment_eq_Icc h, Real.volume_real_Icc_of_le h, zero_sub]

variable {F : Type*} [Field F]

private theorem valMul (a b : SL(2, F)) : (a * b).val = a.val * b.val := rfl

private theorem valInv (a : SL(2, F)) : (a⁻¹).val = Matrix.adjugate a.val := rfl

private theorem conjugateDiagonal (a : F) (ha : a ≠ 0) (x : F)
    (n : SL(2, F)) (hn : n.val = !![1, x; 0, 1]) (k : SL(2, F)) :
    ((n * k)⁻¹ * SpecialLinearGroup.diag2 a ha * (n * k)).val =
      (k⁻¹).val * !![a, (a - a⁻¹) * x; 0, a⁻¹] * k.val := by
  have h : (n⁻¹ * SpecialLinearGroup.diag2 a ha * n).val =
      !![a, (a - a⁻¹) * x; 0, a⁻¹] := by
    rw [valMul, valMul,
      valInv, hn, SpecialLinearGroup.diag2_coe' ha, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [← h, ← valMul, ← valMul, _root_.mul_inv_rev]
  simp only [mul_assoc]

private theorem byRows (v : AbsoluteValue F ℝ) (r : F → F → ℝ)
    (K : Set SL(2, F)) (w : F → ℝ)
    (hr : ∀ g k : SL(2, F), k ∈ K → ∀ i : Fin 2,
      r ((g * k).val i 0) ((g * k).val i 1) = r (g.val i 0) (g.val i 1))
    (h₀ : ∀ a, r 0 a = v a) (h₁ : ∀ a, r a 0 = v a)
    (hw : ∀ x, Real.log (r 1 x) = w x) (hp : ∀ x, 0 ≤ w x) :
    SL2WeightFormula F v r K w := by
  unfold SL2WeightFormula
  intro H
  have hi (g k : SL(2, F)) (hk : k ∈ K) (b : Bool) : H b (g * k) = H b g := by
    cases b
    · exact congrArg Real.log (hr g k hk 0)
    · exact congrArg (fun t => -Real.log t) (hr g k hk 1)
  refine ⟨hi, ?_, ?_, ?_⟩
  · intro g hg
    have hd := g.property
    rw [det_fin_two, hg, mul_zero, sub_zero] at hd
    have he : g.val 1 1 = (g.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hd
    change -Real.log (r _ _) = _
    rw [hg, h₀, he, map_inv₀, Real.log_inv, neg_neg]
  · intro g hg
    change Real.log (r _ _) = _
    rw [hg, h₁]
  · intro a ha _ γ
    constructor
    · have e : (1 - a ^ 2) * (1 - (a⁻¹) ^ 2) = -((a - a⁻¹) ^ 2) := by
        field_simp
        ring
      rw [e, v.map_neg, map_pow, Real.sqrt_sq (v.nonneg _)]
    intro x k hk n
    refine ⟨conjugateDiagonal a ha x n rfl k, ?_⟩
    have ht : H true (n * k) = 0 := by
      rw [hi n k hk]
      change -Real.log (r 0 1) = 0
      rw [h₀, map_one, Real.log_one, neg_zero]
    have hf : H false (n * k) = w x := (hi n k hk false).trans (hw x)
    rw [intervalWeight _ (neg_nonpos.mpr (hf.symm ▸ hp x)) (by simp [ht]), neg_neg, hf]

private theorem maxRows (v : AbsoluteValue F ℝ)
    (hv : ∀ a b, v (a + b) ≤ max (v a) (v b))
    (g k : SL(2, F)) (hk : ∀ i j, v (k.val i j) ≤ 1) (i : Fin 2) :
    max (v ((g * k).val i 0)) (v ((g * k).val i 1)) =
      max (v (g.val i 0)) (v (g.val i 1)) := by
  let m (a : SL(2, F)) := max (v (a.val i 0)) (v (a.val i 1))
  have le (a b : SL(2, F)) (hb : ∀ s t, v (b.val s t) ≤ 1) : m (a * b) ≤ m a := by
    have aux (j : Fin 2) : v ((a * b).val i j) ≤ m a := by
      rw [valMul, Matrix.mul_apply, Fin.sum_univ_two]
      apply (hv _ _).trans
      rw [map_mul, map_mul]
      exact max_le_max (mul_le_of_le_one_right (v.nonneg _) (hb _ _))
        (mul_le_of_le_one_right (v.nonneg _) (hb _ _))
    exact max_le (aux 0) (aux 1)
  have hi : ∀ s t, v ((k⁻¹).val s t) ≤ 1 := by
    intro s t
    rw [valInv, adjugate_fin_two]
    fin_cases s <;> fin_cases t <;> simp [v.map_neg, hk]
  exact le_antisymm (le g k hk) (by simpa only [mul_inv_cancel_right] using le (g * k) k⁻¹ hi)

private theorem euclideanRows (g k : SL(2, ℝ)) (hk : k.val * k.valᵀ = 1) (i : Fin 2) :
    Real.sqrt (((g * k).val i 0) ^ 2 + ((g * k).val i 1) ^ 2) =
      Real.sqrt ((g.val i 0) ^ 2 + (g.val i 1) ^ 2) := by
  have h : (g * k).val * (g * k).valᵀ = g.val * g.valᵀ := by
    rw [valMul, transpose_mul, mul_assoc, ← mul_assoc k.val, hk, one_mul]
  congr 1
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, sq, transpose_apply] using congrArg (fun A => A i i) h

theorem sl2Weight : SL2WeightStatement.{u} := by
  constructor
  · intro F _ _ _ _ _ v
    refine byRows v _ _ _ (maxRows v (LocalField.residueNormalizedAbsoluteValue_add_le_max F))
      (fun a => ?_) (fun a => ?_) (fun _ => by simp) (fun x => Real.log_nonneg (le_max_left _ _))
    · simp
    · simp
  · refine byRows AbsoluteValue.abs _ _ _ euclideanRows
      (fun a => ?_) (fun a => ?_) (fun x => ?_) (fun x => ?_)
    · simp [Real.sqrt_sq_eq_abs]
    · simp [Real.sqrt_sq_eq_abs]
    · simp only [one_pow]
      exact Real.log_sqrt (by positivity)
    · exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg x))) (by norm_num)

end Langlands.Stabilization.Ordinary.Local
