import Langlands.Stabilization.Local.WeightedReal.HeightDecay
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Linarith

/-! # Moment bound for a finite sum of spectral families -/

noncomputable section

open MeasureTheory Langlands.Analysis
open scoped Manifold FourierTransform SchwartzMap NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

private theorem moment_schwartz (i : B →L[ℝ] A) (g : 𝓢(B, ℂ)) (N k : ℕ) :
    Integrable (fun t => (1 + ‖i t‖) ^ N * (‖t‖ ^ k * ‖g t‖)) := by
  induction N generalizing k with
  | zero => simpa using g.integrable_pow_mul volume k
  | succ N ih =>
    refine ((ih k).add ((ih (k + 1)).const_mul ‖i‖)).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply, pow_succ]
    calc
      _ ≤ (1 + ‖i t‖) ^ N * (1 + ‖i‖ * ‖t‖) * (‖t‖ ^ k * ‖g t‖) := by
        gcongr
        exact i.le_opNorm t
      _ = _ := by ring

private theorem cutoff_kernel (i : B →L[ℝ] A) (b : ManifoldTestFunction 𝓘(ℝ, B) B)
    (N : ℕ) : Continuous (fun t => heightHat b.val (-t)) ∧
      Integrable (fun t => (1 + ‖i t‖) ^ N * ‖heightHat b.val (-t)‖) := by
  let g : 𝓢(B, ℂ) := b.hasCompactSupport.toSchwartzMap (contMDiff_iff_contDiff.mp b.contMDiff)
  have heq : (fun t => heightHat b.val (-t)) = ⇑(𝓕 g : 𝓢(B, ℂ)) := by
    rw [SchwartzMap.fourier_coe]
    have hh : heightHat b.val = 𝓕⁻ b.val := by
      funext t
      rw [Real.fourierInv_eq]
      rfl
    funext t
    rw [hh, Real.fourierInv_eq_fourier_neg, neg_neg]
    rfl
  refine ⟨by rw [heq]; exact (𝓕 g : 𝓢(B, ℂ)).continuous, ?_⟩
  simpa only [← heq, pow_zero, one_mul] using moment_schwartz i (𝓕 g) N 0

omit [InnerProductSpace ℝ A] in
private theorem weight_shift (u v : A) (N : ℕ) :
    (1 + ‖u‖) ^ N ≤ (1 + ‖u + v‖) ^ N * (1 + ‖v‖) ^ N := by
  rw [← mul_pow]
  have hu : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by simpa using norm_sub_le (u + v) v
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (norm_nonneg (u + v)) (norm_nonneg v)]

private theorem cutoff_one (i : B →L[ℝ] A) (b : B → ℂ) (N : ℕ)
    (hc : Continuous (fun t => heightHat b (-t)))
    (hm : Integrable (fun t => (1 + ‖i t‖) ^ N * ‖heightHat b (-t)‖))
    (J : A → ℂ) (hJ : Continuous J) (m a : ℝ) (hm₀ : 0 ≤ m)
    (h : ∀ v, ‖J v‖ * (1 + m) ^ N * (1 + ‖v‖) ^ N ≤ a) (u : A) :
    Integrable (fun t => J (u + i t) * heightHat b (-t)) ∧
      ‖spectralCutoff i J b u‖ * (1 + m) ^ N * (1 + ‖u‖) ^ N ≤ cutoffMoment i b N * a := by
  let w := (1 + m) ^ N * (1 + ‖u‖) ^ N
  let f := fun t => J (u + i t) * heightHat b (-t)
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith)) (one_le_pow₀ (by simp))
  have hbound (t : B) : ‖f t‖ * w ≤ ((1 + ‖i t‖) ^ N * ‖heightHat b (-t)‖) * a := by
    dsimp only [f, w]
    rw [norm_mul]
    calc
      _ ≤ ‖J (u + i t)‖ * ‖heightHat b (-t)‖ * ((1 + m) ^ N *
          ((1 + ‖u + i t‖) ^ N * (1 + ‖i t‖) ^ N)) := by
        gcongr
        exact weight_shift u (i t) N
      _ = ((1 + ‖i t‖) ^ N * ‖heightHat b (-t)‖) *
          (‖J (u + i t)‖ * (1 + m) ^ N * (1 + ‖u + i t‖) ^ N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)
  have hf : Integrable f := by
    refine (hm.mul_const a).mono' ((hJ.comp (continuous_const.add i.continuous)).mul hc
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    exact (le_mul_of_one_le_right (norm_nonneg _) hw).trans (hbound t)
  refine ⟨hf, ?_⟩
  rw [mul_assoc]
  calc
    _ ≤ (∫ t, ‖f t‖) * w := mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm f)
      (zero_le_one.trans hw)
    _ = ∫ t, ‖f t‖ * w := (integral_mul_const w _).symm
    _ ≤ _ := by
      unfold cutoffMoment
      rw [← integral_mul_const]
      exact integral_mono (hf.norm.mul_const w) (hm.mul_const a) hbound

private theorem weighted_seminorm {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TopologicalSpace T] {κ : Type*} (s : Finset κ) (d : κ → ℂ)
    (α : κ → Seminorm ℂ T) (ha : ∀ k ∈ s, Continuous (α k)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ f, β f = c * ∑ k ∈ s, ‖d k‖ * α k f := by
  let β : Seminorm ℂ T := NNReal.mk c hc • (∑ k ∈ s, ‖d k‖₊ • α k : Seminorm ℂ T)
  have he (f : T) : β f = c * ∑ k ∈ s, ‖d k‖ * α k f := by
    change c * (FunLike.coeAddMonoidHom _ _ _ (∑ k ∈ s, ‖d k‖₊ • α k) f) = _
    simp only [map_sum, Finset.sum_apply, FunLike.coeAddMonoidHom_apply,
      smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnnorm]
  refine ⟨β, ?_, he⟩
  rw [show ⇑β = _ from funext he]
  exact continuous_const.mul (continuous_finsetSum s fun k hk => continuous_const.mul (ha k hk))

/-- The moment `cutoffMoment` is finite, and a finite combination of spectral
families with product bounds keeps the bound after the projected cutoff, with the
seminorm `cutoffMoment i b N * ∑ k ∈ s, ‖d k‖ * α k`. -/
theorem heightDecay (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
    (P : Type*) [SeminormedAddCommGroup P] (ι κ : Type*) :
    HeightDecayStatement A B T P ι κ := by
  intro i b N
  obtain ⟨hc, hm⟩ := cutoff_kernel i b N
  refine ⟨hm, ?_⟩
  intro s d μ J α ha hj hbound F
  obtain ⟨β, hβ, he⟩ := weighted_seminorm s d α ha (cutoffMoment i b.val N)
    (integral_nonneg fun _ => by positivity)
  refine ⟨β, hβ, he, ?_⟩
  intro τ f u
  let G := fun k t => J k τ f (u + i t) * heightHat b.val (-t)
  have hint (k) (hk : k ∈ s) : Integrable (fun t => d k * G k t) :=
    ((cutoff_one i b.val N hc hm _ (hj k hk τ f) _ _ (norm_nonneg (μ τ))
      (hbound k hk τ f) u).1).const_mul _
  have hex : spectralCutoff i (F τ f) b.val u =
      ∑ k ∈ s, d k * spectralCutoff i (J k τ f) b.val u := by
    simp only [spectralCutoff, F, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum s hint]
    simp only [integral_const_mul, G]
  have hcF : Continuous (F τ f) := continuous_finsetSum s fun k hk =>
    continuous_const.mul (hj k hk τ f)
  have hbF (v : A) : ‖F τ f v‖ * (1 + ‖μ τ‖) ^ N * (1 + ‖v‖) ^ N ≤
      ∑ k ∈ s, ‖d k‖ * α k f := by
    calc
      _ ≤ (∑ k ∈ s, ‖d k * J k τ f v‖) * (1 + ‖μ τ‖) ^ N * (1 + ‖v‖) ^ N := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (norm_sum_le _ _) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, mul_assoc, mul_assoc, ← mul_assoc ‖J k τ f v‖]
        exact mul_le_mul_of_nonneg_left (hbound k hk τ f v) (norm_nonneg _)
  obtain ⟨hIF, hprod⟩ := cutoff_one i b.val N hc hm _ hcF _ _ (norm_nonneg (μ τ)) hbF u
  rw [he]
  refine ⟨hIF, hex, hprod, le_trans ?_ hprod⟩
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (norm_nonneg (μ τ)) (norm_nonneg u)]

end Langlands.Stabilization.Local.WeightedReal
