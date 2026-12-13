import Langlands.Analysis.QuadraticDilationWeights

/-! # Uniform bounds for dilation differences of quadratic oscillatory integrals -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Analysis
namespace QuadraticDilation
open Set Filter MeasureTheory Complex
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →ₗ[ℝ] E} {B : LinearMap.BilinForm ℝ E} [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} {k : ℤ} {w a : E → ℂ}
  {R s ε : ℝ}

private def osc (μ : Measure E) (B : LinearMap.BilinForm ℝ E) (w a : E → ℂ) :=
  weighted μ (fun x => phase B x * w x) a

private def jacCoeff (J : E →ₗ[ℝ] E) : ℂ :=
  ((deriv (fun v => (jac J v)⁻¹) 0 : ℝ) : ℂ) + 2 * I

private lemma osc_parts (h : Cone μ S J) (hB : Compatible B J) (hw : Symbol J k w)
    (ha : Supported R a) (hac : ContDiffOn ℝ ∞ a S) (he : 0 ≤ ε) (hb : Bounded S 1 ε a)
    (hs : 0 < s) :
    let z := fun x => w x * W B J x
    2 * I * osc μ B w a s = jacCoeff J * osc μ B z a s - osc μ B (X J z) a s - osc μ B z (X J a) s := by
  intro z
  have hz : Symbol J (k + -2) z := hw.mul (symbol_W hB)
  have hf := (smooth_phase B).mul hz.smooth
  have hp := weighted_parts h ha hac he hb hf hs
  have hi {l : ℤ} {u : E → ℂ} (hu : Symbol J l u) :=
    integrable_mul h ha hac.continuousOn (fun _ hx => hb.val hx)
      ((smooth_phase B).mul hu.smooth).continuous hs
  have heq : weighted μ (X J (fun x => phase B x * z x)) a s =
      2 * I * osc μ B w a s - 2 * I * osc μ B z a s + osc μ B (X J z) a s := by
    unfold osc weighted
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hi hw).const_mul _) ((hi hz).const_mul _),
      ← integral_add (f := fun x => 2 * I * (phase B x * w x * a (s • x)) -
        2 * I * (phase B x * z x * a (s • x)))
        (((hi hw).const_mul _).sub ((hi hz).const_mul _)) (hi hz.diff)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [X_mul ((smooth_phase B).differentiable (by simp) x)
      (hz.smooth.differentiable (by simp) x), X_phase hB]
    have he' : z x * (1 + quad (posForm B J) x) = w x := by
      unfold z W
      rw [mul_assoc, inv_mul_cancel₀ (hB.ne x), mul_one]
    rw [← he']
    ring
  rw [heq] at hp
  unfold osc jacCoeff at *
  linear_combination hp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma diff_integral (n : ℕ) {f : ℝ → E → ℂ} (hi : ∀ s, 0 < s → Integrable (f s) μ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => dilationDifference n (fun s => f s x) t) μ ∧
    dilationDifference n (fun s => ∫ x, f s x ∂μ) t =
      ∫ x, dilationDifference n (fun s => f s x) t ∂μ := by
  induction n generalizing t with
  | zero => exact ⟨hi t ht, rfl⟩
  | succ n ih =>
    obtain ⟨h₁,e₁⟩ := ih ht
    obtain ⟨h₂,e₂⟩ := ih (half_pos ht)
    simp only [dilationDifference, e₁, e₂]
    exact ⟨((h₁.const_mul _).sub h₂).div_const _, by
      rw [integral_div, integral_sub (h₁.const_mul _) h₂, integral_const_mul]⟩

private def value (n : ℕ) (μ : Measure E) (B : LinearMap.BilinForm ℝ E) (w a : E → ℂ) :=
  dilationDifference n (fun s => (s : ℂ)⁻¹ ^ n * osc μ B w a s)

private lemma diff_parts (n : ℕ) (h : Cone μ S J) (hB : Compatible B J) (hw : Symbol J k w)
    (ha : Supported R a) (hac : ContDiffOn ℝ ∞ a S) (he : 0 ≤ ε) (hb : Bounded S 1 ε a)
    {t : ℝ} (ht : 0 < t) :
    let z := fun x => w x * W B J x
    2 * I * value n μ B w a t = jacCoeff J * value n μ B z a t - value n μ B (X J z) a t -
      value n μ B z (X J a) t := by
  intro z
  let f (u b : E → ℂ) := fun s : ℝ => (s : ℂ)⁻¹ ^ n * osc μ B u b s
  have H := dilationDifference.congr (f := fun s => 2 * I * f w a s)
    (g := ((fun s => jacCoeff J * f z a s) - f (X J z) a - f z (X J a))) n ht (by
      intro s hs
      simp only [Pi.sub_apply, f]
      have hp := osc_parts h hB hw ha hac he hb hs
      change 2 * I * osc μ B w a s = jacCoeff J * osc μ B z a s - osc μ B (X J z) a s -
        osc μ B z (X J a) s at hp
      linear_combination ((s : ℂ)⁻¹ ^ n) * hp)
  simp only [dilationDifference.sub, dilationDifference.const_mul, Pi.sub_apply] at H
  exact H

private lemma initial (n : ℕ) (h : Cone μ S J) (B : LinearMap.BilinForm ℝ E)
    (hw : Symbol J k w) (ha : Supported R a) (hac : ContDiffOn ℝ ∞ a S)
    (hb : Bounded S n ε a) {t : ℝ} (ht : 0 < t) :
    value n μ B w a t = ∫ x, phase B x * w x * dilationDifference n
        (fun s => (s : ℂ)⁻¹ ^ n * a (s • x)) t ∂μ := by
  let f (s : ℝ) (x : E) := phase B x * w x * ((s : ℂ)⁻¹ ^ n * a (s • x))
  have hf (s : ℝ) : f s = fun x => (s : ℂ)⁻¹ ^ n * (phase B x * w x * a (s • x)) := by
    funext x; unfold f; ring
  have hi (s) (hs : 0 < s) : Integrable (f s) μ := by
    rw [hf s]
    exact (integrable_mul h ha hac.continuousOn (fun _ hx => hb.val hx)
      ((smooth_phase B).mul hw.smooth).continuous hs).const_mul _
  refine (dilationDifference.congr (g := fun s => ∫ x, f s x ∂μ) n ht ?_).trans
    ((diff_integral n hi ht).2.trans ?_)
  · intro s hs
    rw [hf s, integral_const_mul]
    rfl
  · simp only [f, dilationDifference.const_mul]

private lemma estimate (n m : ℕ) (R : ℝ) (h : Cone μ S J) (hB : Compatible B J)
    (hw : Symbol J k w) (hk : k + n - 2*m < -(Module.finrank ℝ E : ℤ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : E → ℂ}, Supported R a → ContDiffOn ℝ ∞ a S →
      ∀ {ε}, 0 ≤ ε → Bounded S (n+m) ε a → ∀ {t}, 0 < t → ‖value n μ B w a t‖ ≤ C * ε := by
  induction m generalizing k w with
  | zero =>
    obtain ⟨A,hA,hA'⟩ := hw.bound
    let g (x : E) := A * (1+‖x‖)^(k + n : ℤ)
    have hi : Integrable g μ := by
      have hd : (Module.finrank ℝ E : ℝ) < -((k + n : ℤ) : ℝ) := by
        exact_mod_cast (show (Module.finrank ℝ E : ℤ) < -(k + n) by omega)
      have H := integrable_one_add_norm (μ := μ) hd
      simp only [neg_neg, Real.rpow_intCast] at H
      exact H.const_mul A
    refine ⟨|∫ x, g x ∂μ|+1, by positivity, ?_⟩
    intro a ha hac ε he hb t ht
    rw [initial n h B hw ha hac hb ht]
    refine (norm_integral_le_of_norm_le (hi.mul_const ε) ?_).trans ?_
    · filter_upwards [h.full] with x hx
      have H := difference_bound h.op n (x := x) (fun _ hs => h.ray hx hs) hac he hb ht
      rw [norm_mul, norm_mul, norm_phase, one_mul]
      refine (mul_le_mul (hA' x) H (norm_nonneg _) (by positivity)).trans ?_
      unfold g
      rw [zpow_add₀ (by positivity : 1 + ‖x‖ ≠ 0), zpow_natCast, ← mul_assoc, ← mul_assoc]
      gcongr
      linarith
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) he
  | succ m ih =>
    let z := fun x => w x * W B J x
    have hz : Symbol J (k + -2) z := hw.mul (symbol_W hB)
    obtain ⟨C,hC,h₁⟩ := ih hz (by omega)
    obtain ⟨D,hD,h₂⟩ := ih hz.diff (by omega)
    obtain ⟨A,hA,h₃⟩ := bound_X h.op R (n+m) J
    refine ⟨(‖jacCoeff J‖ * C + D + C*A)/2, by positivity, ?_⟩
    intro a ha hac ε he hb t ht
    have hb' : Bounded S (n+m) ε a := fun j hj => hb j (by omega)
    have hb₁ : Bounded S 1 ε a := fun j hj => hb j (by omega)
    have H := h₁ ha hac he hb' ht
    have H' := h₂ ha hac he hb' ht
    have H'' := h₁ (ha.X J) (smooth_X h.op hac J) (mul_nonneg hA.le he) (h₃ ha hac he hb) ht
    have heq : 2 * ‖value n μ B w a t‖ = ‖jacCoeff J * value n μ B z a t -
        value n μ B (X J z) a t - value n μ B z (X J a) t‖ := by
      have heq := congrArg norm (diff_parts n h hB hw ha hac he hb₁ ht)
      rw [norm_mul, norm_mul, norm_I, mul_one, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at heq
      exact heq
    have Hs := heq.le.trans ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) H''))
    rw [norm_mul] at Hs
    linarith only [Hs, H', mul_le_mul_of_nonneg_left H (norm_nonneg (jacCoeff J))]

end QuadraticDilation

open QuadraticDilation

universe u

theorem quadraticDilationEstimate : QuadraticDilationEstimateStatement.{u} := by
  intro E _ _ _ _ _ μ _ B hB J hJ hself hp S ho hf hs n R _
  have h : Cone μ S J := ⟨ho, hf, hs⟩
  have hc : Compatible B J := ⟨hB, hJ, hself, hp⟩
  let m := (Module.finrank ℝ E + n) / 2 + 1
  obtain ⟨C,hC,H⟩ := estimate n m R h hc (symbol_const J 1) (by unfold m; omega)
  refine ⟨n+m,C,hC,?_⟩
  intro a ha hac ε he hb t ht _
  simpa only [value, osc, weighted, phase, quad, mul_one] using
    H (a := a) (fun x hx => ha x hx.le) hac he hb ht

end Langlands.Analysis
