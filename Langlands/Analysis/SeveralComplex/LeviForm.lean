import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The real Levi form

For a function `u` on a complex normed space `V` with values in a real normed space, the real
Levi form at `z` is the real bilinear form
`L u z (a, b) = D²u(z)(a, b) + D²u(z)(i a, i b)`.
For real `u` it is `4` times the real part of the complex Hessian `∂²u / ∂z ∂z̄`, so up to a
constant factor it is the symmetric form attached to `i ∂∂̄ u`. This file proves its basic calculus, that it vanishes on holomorphic
functions and on their real parts, that a real `C²` function with vanishing Levi form on a
convex open set is the real part of a holomorphic function there, and the cyclic identity
satisfied by the derivatives of a Levi form (the closedness of `i ∂∂̄ u`). -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Complex
open scoped ContDiff

namespace Langlands.Analysis.SeveralComplex

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by `i` as a real linear map. -/
def mulI : V →L[ℝ] V := ((I : ℂ) • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

@[simp] theorem mulI_apply (v : V) : mulI v = I • v := rfl

/-- The real Levi form `L u z (a, b) = D²u(z)(a, b) + D²u(z)(i a, i b)`. -/
def leviForm (u : V → F) (z : V) : V →L[ℝ] V →L[ℝ] F :=
  fderiv ℝ (fderiv ℝ u) z + (fderiv ℝ (fderiv ℝ u) z).bilinearComp mulI mulI

theorem leviForm_apply (u : V → F) (z a b : V) :
    leviForm u z a b = fderiv ℝ (fderiv ℝ u) z a b + fderiv ℝ (fderiv ℝ u) z (I • a) (I • b) :=
  rfl

/-- The Levi form is invariant under multiplication of both arguments by `i`. -/
theorem leviForm_I_smul (u : V → F) (z a b : V) :
    leviForm u z (I • a) (I • b) = leviForm u z a b := by
  simp only [leviForm_apply, smul_smul, I_mul_I, neg_one_smul, map_neg,
    neg_apply, neg_neg]
  exact add_comm _ _

/-- The Levi form of a `C²` function is symmetric. -/
theorem leviForm_symm {u : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) (a b : V) :
    leviForm u z a b = leviForm u z b a := by
  have h := hu.isSymmSndFDerivAt (by simp)
  rw [leviForm_apply, leviForm_apply, h a b, h (I • a) (I • b)]

/-- The Levi form at `z` depends only on the germ of the function at `z`. -/
theorem leviForm_congr {u v : V → F} {z : V} (h : u =ᶠ[𝓝 z] v) : leviForm u z = leviForm v z := by
  simp only [leviForm, (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem differentiableAt_fderiv_of_contDiffAt {u : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) :
    DifferentiableAt ℝ (fderiv ℝ u) z :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

/-- The Levi form commutes with continuous linear maps. -/
theorem leviForm_comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ℓ : F →L[ℝ] G) {u : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) (a b : V) :
    leviForm (fun w => ℓ (u w)) z a b = ℓ (leviForm u z a b) := by
  have h1 : fderiv ℝ (fun w => ℓ (u w)) =ᶠ[𝓝 z] fun w => ℓ.comp (fderiv ℝ u w) := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact (ℓ.hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun w => ℓ.comp (fderiv ℝ u w)) z =
      (ContinuousLinearMap.compL ℝ V F G ℓ).comp (fderiv ℝ (fderiv ℝ u) z) :=
    ((ContinuousLinearMap.compL ℝ V F G ℓ).hasFDerivAt.comp z
      (differentiableAt_fderiv_of_contDiffAt hu).hasFDerivAt).fderiv
  simp only [leviForm_apply, h1.fderiv_eq, h2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, map_add]

/-- The Levi form is additive on `C²` functions. -/
theorem leviForm_add {u v : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    leviForm (fun w => u w + v w) z = leviForm u z + leviForm v z := by
  have h1 : fderiv ℝ (fun w => u w + v w) =ᶠ[𝓝 z] fun w => fderiv ℝ u w + fderiv ℝ v w := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with w hu' hv'
    exact fderiv_add (hu'.differentiableAt (by simp)) (hv'.differentiableAt (by simp))
  have h2 : fderiv ℝ (fun w => fderiv ℝ u w + fderiv ℝ v w) z =
      fderiv ℝ (fderiv ℝ u) z + fderiv ℝ (fderiv ℝ v) z :=
    fderiv_add (differentiableAt_fderiv_of_contDiffAt hu)
      (differentiableAt_fderiv_of_contDiffAt hv)
  ext a b
  simp only [leviForm_apply, h1.fderiv_eq, h2, add_apply]
  abel

/-- The Levi form of a negated function. -/
theorem leviForm_neg {u : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) :
    leviForm (fun w => -u w) z = -leviForm u z := by
  ext a b
  have := leviForm_comp_clm (-ContinuousLinearMap.id ℝ F) hu a b
  simpa using this

/-- The Levi form of a difference of `C²` functions. -/
theorem leviForm_sub {u v : V → F} {z : V} (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    leviForm (fun w => u w - v w) z = leviForm u z - leviForm v z := by
  simp only [sub_eq_add_neg]
  rw [leviForm_add hu hv.neg, leviForm_neg hv]

/-- The Levi form of a constant function vanishes. -/
theorem leviForm_const (c : F) (z : V) : leviForm (fun _ : V => c) z = 0 := by
  ext a b
  simp [leviForm_apply]

end Defs

section Quadratic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem hasFDerivAt_bilin_self (B : V →L[ℝ] V →L[ℝ] ℝ) (w : V) :
    HasFDerivAt (fun z => B z z) (B w + B.flip w) w := by
  refine (B.hasFDerivAt_of_bilinear (hasFDerivAt_id w) (hasFDerivAt_id w)).congr_fderiv ?_
  ext v
  simp

/-- The Levi form of the quadratic function `z ↦ B(z, z)`. -/
theorem leviForm_bilin_self (B : V →L[ℝ] V →L[ℝ] ℝ) (z a b : V) :
    leviForm (fun w => B w w) z a b = B a b + B b a + B (I • a) (I • b) + B (I • b) (I • a) := by
  have h1 : fderiv ℝ (fun w => B w w) = fun w => (B + B.flip) w := by
    funext w
    simpa using (hasFDerivAt_bilin_self B w).fderiv
  have h2 : fderiv ℝ (fun w => (B + B.flip) w) z = B + B.flip :=
    (B + B.flip).fderiv
  rw [leviForm_apply, h1, h2]
  simp only [add_apply, ContinuousLinearMap.flip_apply]
  abel

end Quadratic

section Third

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of `w ↦ Φ w a b` for a differentiable family of bilinear maps. -/
theorem fderiv_apply_apply {Φ : V → V →L[ℝ] V →L[ℝ] F} {z : V} (hΦ : DifferentiableAt ℝ Φ z)
    (a b c : V) : fderiv ℝ (fun w => Φ w a b) z c = fderiv ℝ Φ z c a b := by
  have h := (hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
  rw [h.fderiv]
  simp

/-- The derivative of `w ↦ L u w (a, b)` in terms of the third derivative of `u`. -/
theorem fderiv_leviForm_apply {u : V → F} {z : V} (hu : ContDiffAt ℝ 3 u z) (a b c : V) :
    fderiv ℝ (fun w => leviForm u w a b) z c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z c a b +
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z c (I • a) (I • b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) z :=
    differentiableAt_fderiv_of_contDiffAt (hu.fderiv_right (m := 2) (by norm_num))
  have hfun : (fun w => leviForm u w a b) =
      fun w => fderiv ℝ (fderiv ℝ u) w a b + fderiv ℝ (fderiv ℝ u) w (I • a) (I • b) := by
    funext w
    simp [leviForm_apply]
  have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
  have h2 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (I • a) z)).clm_apply
    (hasFDerivAt_const (I • b) z)
  have h3 : HasFDerivAt
      (fun w => fderiv ℝ (fderiv ℝ u) w a b + fderiv ℝ (fderiv ℝ u) w (I • a) (I • b)) _ z :=
    h1.add h2
  rw [hfun, h3.fderiv]
  simp

/-- The third derivative of a `C³` function is symmetric in its first two arguments. -/
theorem third_symm₁₂ {u : V → F} {z : V} (hu : ContDiffAt ℝ 3 u z) (x y w : V) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z x y w = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z y x w := by
  have h := (hu.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)
  rw [h x y]

/-- The third derivative of a `C³` function is symmetric in its last two arguments. -/
theorem third_symm₂₃ {u : V → F} {z : V} (hu : ContDiffAt ℝ 3 u z) (x y w : V) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z x y w = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z x w y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) z :=
    differentiableAt_fderiv_of_contDiffAt (hu.fderiv_right (m := 2) (by norm_num))
  have hev : (fun v => fderiv ℝ (fderiv ℝ u) v y w) =ᶠ[𝓝 z]
      fun v => fderiv ℝ (fderiv ℝ u) v w y := by
    filter_upwards [hu.eventually (by simp)] with v hv
    exact (hv.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) y w
  have := congrArg (fun M => M x) (hev.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_apply_apply hd] at this
  exact this

/-- **Cyclic identity** for the derivatives of a Levi form: for a `C³` function `u`,
`D_c L(i a, b) + D_a L(i b, c) + D_b L(i c, a) = 0`, where `D_c L(x, y)` is the derivative in
direction `c` of `w ↦ L u w (x, y)`. It expresses that the form `i ∂∂̄ u` is closed. -/
theorem leviForm_cyclic {u : V → F} {z : V} (hu : ContDiffAt ℝ 3 u z) (a b c : V) :
    fderiv ℝ (fun w => leviForm u w (I • a) b) z c +
      fderiv ℝ (fun w => leviForm u w (I • b) c) z a +
        fderiv ℝ (fun w => leviForm u w (I • c) a) z b = 0 := by
  rw [fderiv_leviForm_apply hu, fderiv_leviForm_apply hu, fderiv_leviForm_apply hu]
  simp only [smul_smul, I_mul_I, neg_one_smul, map_neg, neg_apply]
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z
  have h12 := third_symm₁₂ hu
  have h23 := third_symm₂₃ hu
  have e1 : T c (I • a) b = T (I • a) b c := by rw [h12, h23]
  have e2 : T c a (I • b) = T a (I • b) c := by rw [h12, h23]
  have e3 : T a b (I • c) = T b (I • c) a := by rw [h12, h23]
  have e4 : T b c (I • a) = T (I • a) b c := by rw [h23, h12]
  rw [e1, e2, e3, e4]
  abel

end Third

section Holomorphic

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A complex differentiable function on an open set is real `C^∞` there. -/
theorem contDiffAt_real_of_differentiableOn {h : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {z : V} (hz : z ∈ U) : ContDiffAt ℝ ∞ h z :=
  ((Langlands.Analysis.contDiffOn_of_differentiableOn hU hh).contDiffAt
    (hU.mem_nhds hz)).restrict_scalars ℝ

/-- **The Levi form of a holomorphic function vanishes.** -/
theorem leviForm_eq_zero_of_differentiableOn {h : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {z : V} (hz : z ∈ U) : leviForm h z = 0 := by
  have hz' : ContDiffAt ℝ 2 h z :=
    contDiffAt_infty.1 (contDiffAt_real_of_differentiableOn hU hh hz) 2
  have hsymm := hz'.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z := differentiableAt_fderiv_of_contDiffAt hz'
  have happ : ∀ a b : V,
      fderiv ℝ (fun w => fderiv ℝ h w b) z a = fderiv ℝ (fderiv ℝ h) z a b := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  have hlin : ∀ a b : V,
      fderiv ℝ (fderiv ℝ h) z a (I • b) = I • fderiv ℝ (fderiv ℝ h) z a b := by
    intro a b
    have hev : (fun w => fderiv ℝ h w (I • b)) =ᶠ[𝓝 z] fun w => I • fderiv ℝ h w b := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hdw : DifferentiableAt ℂ h w := hh.differentiableAt (hU.mem_nhds hw)
      rw [hdw.fderiv_restrictScalars ℝ]
      simp
    rw [← happ, hev.fderiv_eq,
      fderiv_fun_const_smul (hd.clm_apply (differentiableAt_const b)) I,
      smul_apply, happ]
  ext a b
  rw [leviForm_apply, hlin (I • a) b, hsymm (I • a) b, hlin b a, hsymm b a, smul_smul, I_mul_I,
    neg_one_smul]
  simp

/-- **The Levi form of the real part of a holomorphic function vanishes.** -/
theorem leviForm_re_eq_zero_of_differentiableOn {h : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {z : V} (hz : z ∈ U) :
    leviForm (fun w => (h w).re) z = 0 := by
  have hz' : ContDiffAt ℝ 2 h z :=
    contDiffAt_infty.1 (contDiffAt_real_of_differentiableOn hU hh hz) 2
  ext a b
  have := leviForm_comp_clm reCLM hz' a b
  simp only [reCLM_apply] at this
  rw [this, leviForm_eq_zero_of_differentiableOn hU hh hz]
  simp

/-- The Levi form of `log ‖G‖²` vanishes where `G` is holomorphic and nonzero. -/
theorem leviForm_log_norm_sq_eq_zero {G : V → ℂ} {U : Set V} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G U) {z : V} (hz : z ∈ U) (hGz : G z ≠ 0) :
    leviForm (fun w => Real.log (‖G w‖ ^ 2)) z = 0 := by
  set U' : Set V := U ∩ G ⁻¹' {x | x / G z ∈ slitPlane} with hU'def
  have hU' : IsOpen U' := hG.continuousOn.isOpen_inter_preimage hU
    (isOpen_slitPlane.preimage (continuous_id.div_const _))
  have hzU' : z ∈ U' := ⟨hz, by simp [hGz, one_mem_slitPlane]⟩
  set k : V → ℂ := fun w => ((2 : ℝ) : ℂ) * log (G w / G z) + ((2 * Real.log ‖G z‖ : ℝ) : ℂ)
    with hkdef
  have hk : DifferentiableOn ℂ k U' := by
    intro w hw
    have hGw : DifferentiableAt ℂ G w := hG.differentiableAt (hU.mem_nhds hw.1)
    have h1 : DifferentiableAt ℂ (fun y => G y / G z) w := by
      simpa only [div_eq_mul_inv] using hGw.mul_const (G z)⁻¹
    have h2 : DifferentiableAt ℂ (fun y => log (G y / G z)) w :=
      h1.clog (show G w / G z ∈ slitPlane from hw.2)
    exact ((h2.const_mul _).add_const _).differentiableWithinAt
  have hev : (fun w => Real.log (‖G w‖ ^ 2)) =ᶠ[𝓝 z] fun w => (k w).re := by
    filter_upwards [hU'.mem_nhds hzU'] with w hw
    have hne : G w / G z ≠ 0 := slitPlane_ne_zero hw.2
    have hGw : G w ≠ 0 := by
      intro h0
      exact hne (by rw [h0, zero_div])
    simp only [hkdef]
    rw [add_re, re_ofReal_mul, ofReal_re, log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hGw) (norm_ne_zero_iff.2 hGz), Real.log_pow]
    push_cast
    ring
  rw [leviForm_congr hev]
  exact leviForm_re_eq_zero_of_differentiableOn hU' hk hzU'

omit [FiniteDimensional ℂ V] in
/-- **Pluriharmonic functions are real parts of holomorphic functions on convex sets.** A real
`C²` function whose Levi form vanishes on a convex open set `s` is the real part of a function
that is complex differentiable on `s`. -/
theorem exists_differentiableOn_re_eq {s : Set V} (hs : Convex ℝ s) (hso : IsOpen s)
    {q : V → ℝ} (hq : ContDiffOn ℝ 2 q s) (hL : ∀ z ∈ s, leviForm q z = 0) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g s ∧ ∀ z ∈ s, (g z).re = q z := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, by simp, by simp⟩
  let Φ : StrongDual ℝ V →L[ℝ] StrongDual ℂ V :=
    (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := V) : StrongDual ℝ V →L[ℝ] StrongDual ℂ V)
  have hΦ : ∀ (f : StrongDual ℝ V) (v : V), Φ f v = (f v : ℂ) - I * (f (I • v) : ℂ) :=
    fun f v => rfl
  let om : V → V →L[ℂ] ℂ := fun z => Φ (fderiv ℝ q z)
  have hq1 : ContDiffOn ℝ 1 (fderiv ℝ q) s := hq.fderiv_of_isOpen hso (by norm_num)
  have hdq : DifferentiableOn ℝ (fderiv ℝ q) s := hq1.differentiableOn (by simp)
  have hdqa : ∀ a ∈ s, DifferentiableAt ℝ (fderiv ℝ q) a := fun a ha =>
    (hdq a ha).differentiableAt (hso.mem_nhds ha)
  have hom : DifferentiableOn ℝ om s := fun a ha =>
    (Φ.differentiableAt.comp a (hdqa a ha)).differentiableWithinAt
  have hfd : ∀ a ∈ s, fderiv ℝ om a = Φ.comp (fderiv ℝ (fderiv ℝ q) a) := fun a ha =>
    (Φ.hasFDerivAt.comp a (hdqa a ha).hasFDerivAt).fderiv
  have hsym : ∀ a ∈ s, ∀ x y, fderiv ℝ om a x y = fderiv ℝ om a y x := by
    intro a ha x y
    have hS := ((hq a ha).contDiffAt (hso.mem_nhds ha)).isSymmSndFDerivAt (by simp)
    have hzero : fderiv ℝ (fderiv ℝ q) a x (I • y) = fderiv ℝ (fderiv ℝ q) a (I • x) y := by
      have h0 := congrArg (fun B => B x (I • y)) (hL a ha)
      simp only [leviForm_apply, smul_smul, I_mul_I, neg_one_smul, map_neg,
        zero_apply] at h0
      linarith
    rw [hfd a ha, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hΦ, hΦ,
      hS x y, hzero, hS (I • x) y]
  obtain ⟨f, hf⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso hom hsym
  have hfd' : DifferentiableOn ℂ f s := fun a ha => (hf a ha).differentiableAt.differentiableWithinAt
  -- the real part of `f` minus `q` has zero derivative on `s`
  have hre : ∀ a ∈ s, HasFDerivAt (fun w => (f w).re - q w) (0 : V →L[ℝ] ℝ) a := by
    intro a ha
    have hfa : HasFDerivAt f ((om a).restrictScalars ℝ : V →L[ℝ] ℂ) a :=
      HasFDerivAt.restrictScalars ℝ (hf a ha)
    have h1 : HasFDerivAt (fun w => (f w).re) (reCLM.comp ((om a).restrictScalars ℝ)) a :=
      reCLM.hasFDerivAt.comp a hfa
    have h2 : HasFDerivAt q (fderiv ℝ q a) a :=
      ((hq a ha).contDiffAt (hso.mem_nhds ha)).differentiableAt (by simp) |>.hasFDerivAt
    convert h1.sub h2 using 1
    ext v
    simp [om, hΦ]
  have hconst : ∀ z ∈ s, (f z).re - q z = (f z₀).re - q z₀ := by
    intro z hz
    refine hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun a ha => (hre a ha).differentiableAt.differentiableWithinAt) (fun a ha => ?_) hz hz₀
    rw [fderivWithin_of_isOpen hso ha]
    exact (hre a ha).fderiv
  refine ⟨fun w => f w - (((f z₀).re - q z₀ : ℝ) : ℂ), ?_, fun z hz => ?_⟩
  · exact hfd'.sub_const _
  · simp only [sub_re, ofReal_re]
    linarith [hconst z hz]

end Holomorphic

end Langlands.Analysis.SeveralComplex
