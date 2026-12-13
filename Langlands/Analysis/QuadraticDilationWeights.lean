import Langlands.Analysis.QuadraticDilationParts
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Decay of the inverse quadratic weight under repeated differentiation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Analysis.QuadraticDilation
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : E →ₗ[ℝ] E} {B : LinearMap.BilinForm ℝ E}

def Growth (k : ℤ) (w : E → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ‖w x‖ ≤ C * (1 + ‖x‖)^k

private def Reg (J : E →ₗ[ℝ] E) (k : ℤ) : ℕ → (E → ℂ) → Prop
  | 0, w => ContDiff ℝ ∞ w ∧ Growth k w
  | m+1, w => Reg J k m w ∧ Reg J k m (X J w)

variable {k l : ℤ} {m : ℕ} {w z : E → ℂ}

private lemma Reg.smooth (h : Reg J k m w) : ContDiff ℝ ∞ w := by
  induction m with
  | zero => exact h.1
  | succ m ih => exact ih h.1

private lemma Reg.add (h : Reg J k m w) (g : Reg J k m z) :
    Reg J k m (fun x => w x + z x) := by
  induction m generalizing w z with
  | zero =>
    obtain ⟨hw,C,hC,h⟩ := h
    obtain ⟨hz,D,hD,g⟩ := g
    refine ⟨hw.add hz, C+D, by positivity, fun x => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h x) (g x))
  | succ m ih =>
    refine ⟨ih h.1 g.1, ?_⟩
    have he : X J (fun x => w x + z x) = fun x => X J w x + X J z x := by
      ext x
      simp [X, fderiv_fun_add (h.smooth.differentiable (by simp) x)
        (g.smooth.differentiable (by simp) x)]
    rw [he]
    exact ih h.2 g.2

private lemma Reg.mul (h : Reg J k m w) (g : Reg J l m z) :
    Reg J (k+l) m (fun x => w x * z x) := by
  induction m generalizing w z with
  | zero =>
    obtain ⟨hw,C,hC,h⟩ := h
    obtain ⟨hz,D,hD,g⟩ := g
    refine ⟨hw.mul hz, C*D, by positivity, fun x => ?_⟩
    rw [norm_mul, zpow_add₀ (by positivity : 1+‖x‖ ≠ 0), mul_mul_mul_comm]
    exact mul_le_mul (h x) (g x) (norm_nonneg _) (by positivity)
  | succ m ih =>
    refine ⟨ih h.1 g.1, ?_⟩
    have he : X J (fun x => w x * z x) = fun x => w x * X J z x + X J w x * z x := by
      funext x
      rw [X_mul (h.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x),
        mul_comm (z x)]
    rw [he]
    exact (ih h.1 g.2).add (ih h.2 g.1)

private lemma reg_const (J : E →ₗ[ℝ] E) (m : ℕ) (c : ℂ) : Reg J 0 m (fun _ => c) := by
  induction m generalizing c with
  | zero => exact ⟨contDiff_const, ‖c‖+1, by positivity, by simp⟩
  | succ m ih =>
    refine ⟨ih c, ?_⟩
    rw [show X J (fun _ => c) = fun _ => 0 by funext x; simp [X]]
    exact ih 0

private lemma Reg.scale (h : Reg J k m w) (c : ℂ) : Reg J k m (fun x => c * w x) := by
  simpa only [zero_add] using (reg_const J m c).mul h

def Symbol (J : E →ₗ[ℝ] E) (k : ℤ) (w : E → ℂ) := ∀ m, Reg J k m w

lemma Symbol.smooth (h : Symbol J k w) : ContDiff ℝ ∞ w := (h 0).1
lemma Symbol.bound (h : Symbol J k w) : Growth k w := (h 0).2
lemma Symbol.diff (h : Symbol J k w) : Symbol J k (X J w) := fun m => (h (m+1)).2
lemma Symbol.mul (h : Symbol J k w) (g : Symbol J l z) :
    Symbol J (k+l) (fun x => w x * z x) := fun m => (h m).mul (g m)
lemma Symbol.add (h : Symbol J k w) (g : Symbol J k z) :
    Symbol J k (fun x => w x + z x) := fun m => (h m).add (g m)
lemma Symbol.scale (h : Symbol J k w) (c : ℂ) :
    Symbol J k (fun x => c * w x) := fun m => (h m).scale c
lemma symbol_const (J : E →ₗ[ℝ] E) (c : ℂ) : Symbol J 0 (fun _ => c) := fun m => reg_const J m c

structure Compatible (B : LinearMap.BilinForm ℝ E) (J : E →ₗ[ℝ] E) : Prop where
  symm : B.IsSymm
  inv : ∀ x, J (J x) = x
  adj : ∀ x y, B (J x) y = B x (J y)
  pos : ∀ x, x ≠ 0 → 0 < B (J x) x

def quad (B : LinearMap.BilinForm ℝ E) (x : E) : ℂ := B x x

def posForm (B : LinearMap.BilinForm ℝ E) (J : E →ₗ[ℝ] E) : LinearMap.BilinForm ℝ E :=
  LinearMap.comp B J

def W (B : LinearMap.BilinForm ℝ E) (J : E →ₗ[ℝ] E) (x : E) : ℂ :=
  (1 + quad (posForm B J) x)⁻¹

def phase (B : LinearMap.BilinForm ℝ E) (x : E) := Complex.exp (Complex.I * quad B x)

variable [FiniteDimensional ℝ E]

lemma smooth_quad (B : LinearMap.BilinForm ℝ E) : ContDiff ℝ ∞ (quad B) :=
  Complex.ofRealCLM.contDiff.comp (B.toContinuousBilinearMap.contDiff.clm_apply contDiff_id)

lemma smooth_phase (B : LinearMap.BilinForm ℝ E) : ContDiff ℝ ∞ (phase B) :=
  (contDiff_const.mul (smooth_quad B)).cexp

omit [FiniteDimensional ℝ E] in
lemma norm_phase (B : LinearMap.BilinForm ℝ E) (x : E) : ‖phase B x‖ = 1 := by
  simp [phase, quad, Complex.norm_exp]

omit [FiniteDimensional ℝ E] in
lemma Compatible.nonneg (h : Compatible B J) (x : E) : 0 ≤ B (J x) x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (h.pos x hx).le

omit [FiniteDimensional ℝ E] in
lemma Compatible.ne (h : Compatible B J) (x : E) : 1 + quad (posForm B J) x ≠ 0 := by
  change (1:ℂ) + ↑(B (J x) x) ≠ 0
  exact_mod_cast (show (1:ℝ) + B (J x) x ≠ 0 by linarith [h.nonneg x])

private lemma growth_quad (B : LinearMap.BilinForm ℝ E) : Growth 2 (quad B) := by
  refine ⟨‖B.toContinuousBilinearMap‖+1, by positivity, fun x => ?_⟩
  rw [quad, Complex.norm_real, show (1+‖x‖)^(2:ℤ) = (1+‖x‖)^2 by norm_cast, pow_two, ← mul_assoc]
  refine (B.toContinuousBilinearMap.le_opNorm₂ x x).trans ?_
  gcongr <;> linarith

private lemma growth_W (h : Compatible B J) : Growth (-2) (W B J) := by
  have hc : Continuous (fun x => B (J x) x) :=
    ((posForm B J).toContinuousBilinearMap.continuous.clm_apply continuous_id)
  obtain ⟨c,hc0,hc'⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' hc.continuousOn
    (a := 0) (fun x hx => h.pos x (by rintro rfl; simp at hx))
  refine ⟨2*(1+c⁻¹), by positivity, fun x => ?_⟩
  have he : c * ‖x‖^2 ≤ B (J x) x := by
    by_cases hx : x = 0
    · simp [hx]
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have H := hc' (‖x‖⁻¹ • x) (by simp [norm_smul, hp.ne'])
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at H
    field_simp at H
    nlinarith
  have hp := h.nonneg x
  have hn : ‖1 + quad (posForm B J) x‖ = 1 + B (J x) x := by
    simpa [Real.norm_of_nonneg (by linarith : 0 ≤ 1+B (J x) x), quad, posForm] using
      Complex.norm_real (1+B (J x) x)
  rw [W, norm_inv, hn, zpow_neg, show (1+‖x‖)^(2:ℤ) = (1+‖x‖)^2 by norm_cast]
  field_simp
  nlinarith [mul_nonneg hc0.le hp, mul_nonneg hc0.le (sq_nonneg (‖x‖-1))]

omit [FiniteDimensional ℝ E] in
private lemma line (x y : E) : HasDerivAt (fun v : ℝ => x + v • y) y 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x

omit [FiniteDimensional ℝ E] in
private lemma along (J : E →ₗ[ℝ] E) (hw : ContDiff ℝ ∞ w) (x : E) :
    HasDerivAt (fun v : ℝ => w (x + v • J x)) (X J w x) 0 := by
  have H := (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (line x (J x))
  simpa [Function.comp_def, X] using H

private lemma deriv_quad (B : LinearMap.BilinForm ℝ E) (x y : E) :
    HasDerivAt (fun v : ℝ => quad B (x + v • y)) (↑(B y x) + ↑(B x y)) 0 := by
  have H := ((B.toContinuousBilinearMap.hasFDerivAt.comp_hasDerivAt 0 (line x y)).clm_apply
    (line x y)).ofReal_comp
  simpa [quad, Function.comp_def] using H

private lemma deriv_Q (h : Compatible B J) (x : E) :
    HasDerivAt (fun v : ℝ => quad B (x + v • J x)) (2 * quad (posForm B J) x) 0 := by
  simpa [quad, posForm, h.symm.eq x (J x), two_mul] using deriv_quad B x (J x)

private lemma deriv_P (h : Compatible B J) (x : E) :
    HasDerivAt (fun v : ℝ => quad (posForm B J) (x + v • J x)) (2 * quad B x) 0 := by
  simpa [quad, posForm, ← h.adj (J x) x, h.inv, two_mul] using deriv_quad (posForm B J) x (J x)

lemma X_phase (h : Compatible B J) (x : E) :
    X J (phase B) x = phase B x * (Complex.I * (2 * quad (posForm B J) x)) := by
  apply (along J (smooth_phase B) x).unique
  simpa [phase] using ((deriv_Q h x).const_mul Complex.I).cexp

private lemma reg_pair (h : Compatible B J) (m : ℕ) :
    Reg J 2 m (quad B) ∧ Reg J 2 m (quad (posForm B J)) := by
  induction m with
  | zero => exact ⟨⟨smooth_quad _, growth_quad _⟩, ⟨smooth_quad _, growth_quad _⟩⟩
  | succ m ih =>
    refine ⟨⟨ih.1, ?_⟩, ⟨ih.2, ?_⟩⟩
    · rw [show X J (quad B) = fun x => 2 * quad (posForm B J) x from
        funext fun x => (along J (smooth_quad _) x).unique (deriv_Q h x)]
      exact ih.2.scale 2
    · rw [show X J (quad (posForm B J)) = fun x => 2 * quad B x from
        funext fun x => (along J (smooth_quad _) x).unique (deriv_P h x)]
      exact ih.1.scale 2

lemma symbol_W (h : Compatible B J) : Symbol J (-2) (W B J) := by
  have hw : ContDiff ℝ ∞ (W B J) := (contDiff_const.add (smooth_quad (posForm B J))).inv h.ne
  intro m
  induction m with
  | zero => exact ⟨hw, growth_W h⟩
  | succ m ih =>
    refine ⟨ih, ?_⟩
    have he : X J (W B J) = fun x => -2 * (quad B x * W B J x * W B J x) := by
      funext x
      apply (along J hw x).unique
      have H := ((deriv_P h x).const_add 1).inv (by simpa using h.ne x)
      simp only [zero_smul, add_zero, div_eq_mul_inv, Pi.inv_def, ← inv_pow] at H
      convert H using 1
      · rfl
      · unfold W; ring
    rw [he]
    exact (((reg_pair h m).1.mul ih).mul ih).scale (-2)

end Langlands.Analysis.QuadraticDilation
