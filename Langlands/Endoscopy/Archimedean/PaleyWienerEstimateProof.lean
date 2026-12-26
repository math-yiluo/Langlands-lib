import Langlands.Endoscopy.Archimedean.PaleyWienerEstimate
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FunProp

/-! # Propagation of Paley–Wiener bounds along a complex line -/

noncomputable section

open Filter
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

private theorem halfPlane {g : ℂ → ℂ} (hg : Differentiable ℂ g) {B C : ℝ}
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ B)
    (hc : ∀ z : ℂ, z.re = 0 → ‖g z‖ ≤ C) : ‖g 1‖ ≤ C := by
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hg.diffContOnCl
    ⟨0, by norm_num, 0, .of_bound B ?_⟩ ?_ (fun x => hc _ (by simp)) (by simp)
  · exact eventually_inf_principal.2 <| Eventually.of_forall fun z hz => by
      simpa using hb z (le_of_lt hz)
  · refine isBoundedUnder_of_eventually_le (a := B) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hb x hx

variable {n : ℕ}

private def line (w : Parameter n) (z : ℂ) : Parameter n := w + (z - 1) • realPart w

private theorem realPart_line (w : Parameter n) (z : ℂ) :
    realPart (line w z) = (z.re : ℂ) • realPart w := by
  ext j
  all_goals simp [realPart, line, Complex.mul_re]
  ring

private theorem norm_add_dual (d : ℝ≥0) {L : Parameter n →L[ℂ] ℂ} (hL : ‖L‖ ≤ 1)
    (v : Parameter n) : ‖((1 + (d : ℝ) : ℝ) : ℂ) + L v‖ ≤ 1 + (d : ℝ) + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · simpa using L.le_of_opNorm_le hL v

private theorem shift_size {r : ℝ} {N : ℕ} {f : Parameter n → ℂ}
    (hf : SliceBound r N f) (d : ℝ≥0) :
    ∃ B : ℝ, ∀ v, weight r d N v * ‖f v‖ ≤ B := by
  obtain ⟨A, _, hA⟩ := hf
  refine ⟨(1 + (d : ℝ)) ^ N * A, fun v => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA v) (by positivity))
  have h : 1 + (d : ℝ) + ‖v‖ ≤ (1 + (d : ℝ)) * (1 + ‖v‖) := by
    linarith [mul_nonneg d.coe_nonneg (norm_nonneg v)]
  unfold weight
  simp only [NNReal.coe_zero, add_zero]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  gcongr

/-- MW IV.1.3, with no enlargement of the radius or degree. -/
theorem imaginaryAxisBound : ImaginaryAxisBoundStatement := by
  intro n r _ d N f hf hs C hC w
  obtain ⟨L, hL, hw⟩ := exists_dual_vector'' ℂ w
  obtain ⟨B, hB⟩ := shift_size hs d
  let g : ℂ → ℂ := fun z =>
    (((1 + (d : ℝ) : ℝ) : ℂ) + L (line w z)) ^ N *
    Complex.exp (-((r * ‖realPart w‖ : ℝ) : ℂ) * z) * f (line w z)
  have hg : Differentiable ℂ g := by
    have hl : Differentiable ℂ (line w) := by unfold line; fun_prop
    exact (((differentiable_const _).add (L.differentiable.comp hl)).pow N).mul
      (((differentiable_const _).mul differentiable_id).cexp) |>.mul (hf.comp hl)
  have he (z : ℂ) (hz : 0 ≤ z.re) :
      ‖g z‖ = ‖((1 + (d : ℝ) : ℝ) : ℂ) + L (line w z)‖ ^ N *
        Real.exp (-(r * ‖realPart (line w z)‖)) * ‖f (line w z)‖ := by
    simp only [g, norm_mul, norm_pow, Complex.norm_exp, neg_mul, Complex.neg_re,
      Complex.re_ofReal_mul, realPart_line, norm_smul, Complex.norm_real, Real.norm_of_nonneg hz]
    ring_nf
  have hle (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ weight r d N (line w z) * ‖f (line w z)‖ := by
    rw [he z hz, weight]
    gcongr
    exact norm_add_dual d hL _
  have h1 : ‖g 1‖ ≤ C := by
    refine halfPlane hg (B := B) (fun z hz => (hle z hz).trans (hB _)) ?_
    intro z hz
    have heq : realPart (line w z) = 0 := by simp [realPart_line, hz]
    refine (hle z hz.ge).trans ?_
    simpa [weight, heq] using hC (line w z) heq
  rw [he _ (by simp)] at h1
  have hline : line w 1 = w := by simp [line]
  change L w = (‖w‖ : ℂ) at hw
  rw [hline, hw, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  exact h1

end Langlands.Endoscopy.Archimedean.PW
