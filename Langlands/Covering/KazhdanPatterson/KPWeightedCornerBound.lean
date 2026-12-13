import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

open scoped InnerProductSpace
open Module
namespace Langlands.KazhdanPatterson.WeightedTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem contract (r s : End ℂ E) (C c : ℝ)
    (hadj : ∀ x y, ⟪r x, y⟫_ℂ = ⟪x, s y⟫_ℂ)
    (hb : ∀ x, ‖s x‖ ≤ C * ‖x‖) (hc : 0 < c) (hC : c * C ^ 2 ≤ 1) (x : E) :
    ‖x - (c : ℂ) • s (r x)‖ ≤ ‖x‖ := by
  have hn := mul_le_mul_of_nonneg_left (hb (r x)) hc.le
  have hsq := pow_le_pow_left₀ (by positivity) hn 2
  have hle : (c * (C * ‖r x‖)) ^ 2 ≤ c * ‖r x‖ ^ 2 := by
    convert mul_le_mul_of_nonneg_right hC (show 0 ≤ c * ‖r x‖ ^ 2 by positivity) using 1 <;> ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← hadj, inner_self_eq_norm_sq_to_K,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have he : RCLike.re ((c : ℂ) * (RCLike.ofReal ‖r x‖ : ℂ) ^ 2) = c * ‖r x‖ ^ 2 := by
    change ((c : ℂ) * (‖r x‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he]
  nlinarith [hsq.trans hle, show 0 ≤ c * ‖r x‖ ^ 2 by positivity]

private theorem boundTrace [FiniteDimensional ℂ E] (T : End ℂ E)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (m : ℕ) (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    ‖LinearMap.trace ℂ E (((1 - d : ℝ) : ℂ)⁻¹ • (T ^ m - (d : ℂ) • 1))‖ ≤
      3 * finrank ℂ E := by
  have hp (x : E) : ‖(T ^ m) x‖ ≤ ‖x‖ := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ', End.mul_apply]; exact (hT _).trans ih
  let b := stdOrthonormalBasis ℂ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (3 : ℝ)) ?_).trans ?_)
  · intro j _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one, one_mul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, End.one_apply, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (show 0 < 1 - d by linarith)]
    apply (inv_mul_le_iff₀ (by linarith : 0 < 1 - d)).2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd, b.norm_eq_one]
    have hj := hp (b j)
    rw [b.norm_eq_one] at hj
    linarith
  · simp [mul_comm]

/-- Turn a finite separator into one with uniformly bounded traces, using a
common adjoint and norm bound for the complementary operator. -/
theorem boundedSeparator {A : Type*} [Ring A] [Algebra ℂ A]
    {B : Type*} [Ring B] [Algebra ℂ B] {ι : Type*} {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] (φ : ∀ i, A →ₐ[ℂ] End ℂ (M i)) (ψ : A →ₐ[ℂ] B)
    (r s : A) (hr : ψ r = 0) (C : ℝ)
    (hadj : ∀ i x y, ⟪φ i r x, y⟫_ℂ = ⟪x, φ i s y⟫_ℂ)
    (hb : ∀ i x, ‖φ i s x‖ ≤ C * ‖x‖) :
    ∃ h : A, ψ h = 1 ∧ (∀ i, φ i r = 1 → φ i h = 0) ∧
      ∀ i, ‖LinearMap.trace ℂ (M i) (φ i h)‖ ≤ 3 * finrank ℂ (M i) := by
  let c := (1 + C ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hC : c * C ^ 2 ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < 1 + C ^ 2)).2 (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - c < 1 by linarith)
  let d := (1 - c) ^ m
  have hd : 0 ≤ d := pow_nonneg (sub_nonneg.mpr hc') _
  have hne : ((1 - d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold d; linarith)
  let t := 1 - (c : ℂ) • (s * r)
  refine ⟨((1 - d : ℝ) : ℂ)⁻¹ • (t ^ m - (d : ℂ) • 1), ?_, ?_, ?_⟩
  · have ht : ψ t = 1 := by simp only [t, map_sub, map_one, map_smul, map_mul, hr, mul_zero, smul_zero, sub_zero]
    rw [map_smul, map_sub, map_pow, ht, one_pow, map_smul, map_one]
    rw [show (1 : B) - (d : ℂ) • 1 = ((1 - d : ℝ) : ℂ) • (1 : B) by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul], inv_smul_smul₀ hne]
  · intro i hi
    have hs : φ i s = 1 := by
      ext x
      apply ext_inner_left ℂ
      intro y
      rw [← hadj, hi, End.one_apply, End.one_apply]
    have ht : φ i t = ((1 - c : ℝ) : ℂ) • (1 : End ℂ (M i)) := by
      simp only [t, map_sub, map_smul, map_mul, hi, hs, map_one, mul_one, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [map_smul, map_sub, map_pow, ht, map_smul, map_one, smul_pow, one_pow, ← Complex.ofReal_pow, sub_self, smul_zero]
  · intro i
    rw [map_smul, map_sub, map_pow, map_smul (φ i), map_one]
    apply boundTrace _ _ _ _ hd hm
    intro x
    simp only [t, map_sub, map_one, map_smul, map_mul, LinearMap.sub_apply, End.one_apply,
      LinearMap.smul_apply, End.mul_apply]
    exact contract _ _ C c (hadj i) (hb i) hc hC x

end Langlands.KazhdanPatterson.WeightedTrace
