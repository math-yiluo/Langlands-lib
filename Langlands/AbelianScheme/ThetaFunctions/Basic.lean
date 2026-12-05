import Langlands.AbelianScheme.ComplexRiemannStatement
import Langlands.Analysis.SeveralComplex.EntireIdentity

/-! # Hermitian forms and spaces of theta functions for a lattice in `ℂ^d`

A `ThetaForm Λ` is a positive definite hermitian form `H` on `ℂ^d`, complex linear in the
first variable, whose imaginary part takes even integer values on `Λ × Λ`. Its theta
functions are the entire functions `f` with `f (z + u) = exp (π H(z, u) + π/2 H(u, u)) f z`
for `u ∈ Λ`; they form the complex vector space `H.thetaSpace`. An integral Riemann form `B`
on `Λ` gives the form `H(x, y) = 2 (B(x, i y) - i B(x, y))`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.AbelianScheme

open Complex ComplexConjugate
open scoped Real

/-- A positive definite hermitian form on `ℂ^d`, complex linear in the first variable, whose
imaginary part takes even integer values on the lattice `Λ`. -/
structure ThetaForm {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ)) where
  /-- The values of the form. -/
  toFun : (Fin d → ℂ) → (Fin d → ℂ) → ℂ
  map_add_left' (x y z : Fin d → ℂ) : toFun (x + y) z = toFun x z + toFun y z
  map_smul_left' (c : ℂ) (x y : Fin d → ℂ) : toFun (c • x) y = c * toFun x y
  conj_symm' (x y : Fin d → ℂ) : toFun y x = conj (toFun x y)
  re_pos' (x : Fin d → ℂ) (hx : x ≠ 0) : 0 < (toFun x x).re
  even_im' (u v : Fin d → ℂ) (hu : u ∈ Λ) (hv : v ∈ Λ) : ∃ k : ℤ, (toFun u v).im = 2 * k

namespace ThetaForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)}

instance : CoeFun (ThetaForm Λ) (fun _ => (Fin d → ℂ) → (Fin d → ℂ) → ℂ) := ⟨toFun⟩

variable (H : ThetaForm Λ)

theorem map_add_left (x y z : Fin d → ℂ) : H (x + y) z = H x z + H y z :=
  H.map_add_left' x y z

theorem map_smul_left (c : ℂ) (x y : Fin d → ℂ) : H (c • x) y = c * H x y :=
  H.map_smul_left' c x y

theorem conj_symm (x y : Fin d → ℂ) : H y x = conj (H x y) :=
  H.conj_symm' x y

theorem re_pos {x : Fin d → ℂ} (hx : x ≠ 0) : 0 < (H x x).re :=
  H.re_pos' x hx

theorem even_im {u v : Fin d → ℂ} (hu : u ∈ Λ) (hv : v ∈ Λ) : ∃ k : ℤ, (H u v).im = 2 * k :=
  H.even_im' u v hu hv

theorem map_add_right (x y z : Fin d → ℂ) : H x (y + z) = H x y + H x z := by
  rw [H.conj_symm (y + z) x, H.map_add_left, map_add, ← H.conj_symm, ← H.conj_symm]

theorem map_smul_right (c : ℂ) (x y : Fin d → ℂ) : H x (c • y) = conj c * H x y := by
  rw [H.conj_symm (c • y) x, H.map_smul_left, map_mul, ← H.conj_symm]

@[simp] theorem map_zero_left (y : Fin d → ℂ) : H 0 y = 0 := by
  simpa using H.map_smul_left 0 0 y

@[simp] theorem map_zero_right (x : Fin d → ℂ) : H x 0 = 0 := by
  simpa using H.map_smul_right 0 x 0

theorem map_neg_left (x y : Fin d → ℂ) : H (-x) y = -H x y := by
  simpa using H.map_smul_left (-1) x y

theorem map_neg_right (x y : Fin d → ℂ) : H x (-y) = -H x y := by
  simpa using H.map_smul_right (-1) x y

theorem map_sub_left (x y z : Fin d → ℂ) : H (x - y) z = H x z - H y z := by
  rw [sub_eq_add_neg, H.map_add_left, H.map_neg_left, ← sub_eq_add_neg]

theorem map_sub_right (x y z : Fin d → ℂ) : H x (y - z) = H x y - H x z := by
  rw [sub_eq_add_neg, H.map_add_right, H.map_neg_right, ← sub_eq_add_neg]

theorem re_symm (x y : Fin d → ℂ) : (H y x).re = (H x y).re := by
  rw [H.conj_symm, conj_re]

theorem im_antisymm (x y : Fin d → ℂ) : (H y x).im = -(H x y).im := by
  rw [H.conj_symm, conj_im]

@[simp] theorem self_im (x : Fin d → ℂ) : (H x x).im = 0 := by
  have h := H.im_antisymm x x
  linarith

theorem self_eq_re (x : Fin d → ℂ) : H x x = ((H x x).re : ℂ) := by
  apply Complex.ext <;> simp

/-- The skew part of `H` is twice its imaginary part. -/
theorem sub_swap (x y : Fin d → ℂ) : H x y - H y x = 2 * ((H x y).im : ℂ) * I := by
  rw [H.conj_symm x y, Complex.sub_conj]
  push_cast
  ring

theorem self_re_nonneg (x : Fin d → ℂ) : 0 ≤ (H x x).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (H.re_pos hx).le

theorem eq_zero_of_self_eq_zero {x : Fin d → ℂ} (hx : H x x = 0) : x = 0 := by
  by_contra h
  have := H.re_pos h
  rw [hx, zero_re] at this
  exact lt_irrefl 0 this

theorem map_ofReal_smul_self (r : ℝ) (x : Fin d → ℂ) :
    H ((r : ℂ) • x) ((r : ℂ) • x) = (r : ℂ) ^ 2 * H x x := by
  rw [H.map_smul_left, H.map_smul_right, conj_ofReal]
  ring

/-! ### Linear maps attached to `H` -/

/-- The real linear map `y ↦ H x y`. -/
def rightReal (x : Fin d → ℂ) : (Fin d → ℂ) →ₗ[ℝ] ℂ where
  toFun := H x
  map_add' := H.map_add_right x
  map_smul' r y := by
    rw [← Complex.coe_smul, H.map_smul_right, conj_ofReal, RingHom.id_apply, real_smul]

/-- The real bilinear map `(x, y) ↦ H x y`, as a continuous map. -/
def realCLM : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap (H.rightReal x)
      map_add' := fun x y => by
        ext z
        simp [rightReal, H.map_add_left]
      map_smul' := fun r x => by
        ext z
        simp [rightReal, ← Complex.coe_smul, H.map_smul_left] }

theorem realCLM_apply (x y : Fin d → ℂ) : H.realCLM x y = H x y := rfl

/-- `H` is bounded: `‖H x y‖ ≤ C ‖x‖ ‖y‖`. -/
theorem exists_bound : ∃ C, 0 ≤ C ∧ ∀ x y : Fin d → ℂ, ‖H x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  ⟨‖H.realCLM‖, ContinuousLinearMap.opNorm_nonneg _, fun x y => by
    rw [← H.realCLM_apply]
    exact H.realCLM.le_opNorm₂ x y⟩

theorem continuous_self : Continuous fun x : Fin d → ℂ => H x x :=
  H.realCLM.continuous₂.comp (continuous_id.prodMk continuous_id)

/-- The complex linear map `z ↦ H z a`. -/
def left (a : Fin d → ℂ) : (Fin d → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => H z a
      map_add' := fun x y => H.map_add_left x y a
      map_smul' := fun c x => H.map_smul_left c x a }

@[simp] theorem left_apply (a z : Fin d → ℂ) : H.left a z = H z a := rfl

/-- `H` dominates a positive multiple of the squared norm. -/
theorem exists_pos : ∃ c > 0, ∀ x : Fin d → ℂ, c * ‖x‖ ^ 2 ≤ (H x x).re := by
  by_cases hS : (Metric.sphere (0 : Fin d → ℂ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin d → ℂ) 1).exists_isMinOn hS
      (continuous_re.comp H.continuous_self).continuousOn
    have hx₀0 : x₀ ≠ 0 := by
      rintro rfl
      simp at hx₀
    refine ⟨(H x₀ x₀).re, H.re_pos hx₀0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hy : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ Metric.sphere (0 : Fin d → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have h : (H x₀ x₀).re ≤ (H (((‖x‖⁻¹ : ℝ) : ℂ) • x) (((‖x‖⁻¹ : ℝ) : ℂ) • x)).re := hmin hy
    rw [H.map_ofReal_smul_self, ← ofReal_pow, re_ofReal_mul] at h
    have h2 : (‖x‖⁻¹) ^ 2 * ‖x‖ ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hn.ne', one_pow]
    calc (H x₀ x₀).re * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (H x x).re) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = (H x x).re := by rw [mul_right_comm, h2, one_mul]
  · refine ⟨1, one_pos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    exfalso
    apply hS
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']

/-! ### Scaling -/

/-- The form `n H` for a positive integer `n`. -/
def scale (n : ℕ) (hn : n ≠ 0) : ThetaForm Λ where
  toFun x y := n * H x y
  map_add_left' x y z := by rw [H.map_add_left, mul_add]
  map_smul_left' c x y := by rw [H.map_smul_left, mul_left_comm]
  conj_symm' x y := by rw [map_mul, map_natCast, H.conj_symm]
  re_pos' x hx := by
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (H.re_pos hx)
  even_im' u v hu hv := by
    obtain ⟨k, hk⟩ := H.even_im hu hv
    refine ⟨n * k, ?_⟩
    simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero, hk]
    push_cast
    ring

@[simp] theorem scale_apply (n : ℕ) (hn : n ≠ 0) (x y : Fin d → ℂ) :
    H.scale n hn x y = n * H x y := rfl

/-! ### Theta functions -/

/-- The factor of automorphy `exp (π H(z, u) + π/2 H(u, u))`. -/
def factor (u z : Fin d → ℂ) : ℂ := cexp (π * H z u + π / 2 * H u u)

theorem factor_ne_zero (u z : Fin d → ℂ) : H.factor u z ≠ 0 := Complex.exp_ne_zero _

/-- Translating the variable of the factor by `a` multiplies it by `exp (π H(a, u))`. -/
theorem factor_add (u z a : Fin d → ℂ) :
    H.factor u (z + a) = cexp (π * H a u) * H.factor u z := by
  rw [factor, factor, ← Complex.exp_add, H.map_add_left]
  ring_nf

/-- The theta functions of `H`: entire functions `f` with
`f (z + u) = exp (π H(z, u) + π/2 H(u, u)) f z` for every `u ∈ Λ`. -/
def thetaSpace : Submodule ℂ ((Fin d → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ u ∈ Λ, ∀ z, f (z + u) = H.factor u z * f z}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun u hu z => by
    simp only [Pi.add_apply, hf.2 u hu z, hg.2 u hu z, mul_add]⟩
  zero_mem' := ⟨differentiable_const 0, fun u _ z => by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun u hu z => by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 u hu z]
    ring⟩

theorem mem_thetaSpace {f : (Fin d → ℂ) → ℂ} :
    f ∈ H.thetaSpace ↔ Differentiable ℂ f ∧ ∀ u ∈ Λ, ∀ z, f (z + u) = H.factor u z * f z :=
  Iff.rfl

/-- The product `f (z - a) f (z - b) f (z + a + b)` of translates of a theta function of `H`
is a theta function of `3 H`. -/
theorem tripleProduct_mem {f : (Fin d → ℂ) → ℂ} (hf : f ∈ H.thetaSpace) (a b : Fin d → ℂ) :
    (fun z => f (z - a) * f (z - b) * f (z + a + b)) ∈ (H.scale 3 three_ne_zero).thetaSpace := by
  refine ⟨?_, fun u hu z => ?_⟩
  · have hd := hf.1
    exact ((hd.comp (differentiable_id.sub_const a)).mul
      (hd.comp (differentiable_id.sub_const b))).mul
      (hd.comp ((differentiable_id.add_const a).add_const b))
  · have h1 := hf.2 u hu (z - a)
    have h2 := hf.2 u hu (z - b)
    have h3 := hf.2 u hu (z + a + b)
    rw [show z - a + u = z + u - a by abel] at h1
    rw [show z - b + u = z + u - b by abel] at h2
    rw [show z + a + b + u = z + u + a + b by abel] at h3
    simp only [h1, h2, h3]
    have hfac : (H.scale 3 three_ne_zero).factor u z =
        H.factor u (z - a) * H.factor u (z - b) * H.factor u (z + a + b) := by
      simp only [factor, scale_apply, ← Complex.exp_add, H.map_add_left, H.map_sub_left]
      congr 1
      push_cast
      ring
    rw [hfac]
    ring

/-! ### The form attached to a Riemann form -/

theorem _root_.Langlands.AbelianScheme.ComplexRiemannForm.realForm_I_smul_left
    (R : ComplexRiemannForm Λ) (x y : Fin d → ℂ) :
    R.realForm (I • x) y = -R.realForm x (I • y) := by
  have h := R.complex_invariant (I • x) y
  rw [smul_smul, I_mul_I, neg_one_smul, LinearMap.map_neg₂] at h
  exact h.symm

theorem _root_.Langlands.AbelianScheme.ComplexRiemannForm.realForm_swap
    (R : ComplexRiemannForm Λ) (x y : Fin d → ℂ) :
    R.realForm y x = -R.realForm x y :=
  (R.alternating.neg_eq x y).symm

/-- The hermitian form `H(x, y) = 2 (B(x, i y) - i B(x, y))` of a Riemann form `B`. Its real
part at `(x, x)` is `2 B(x, i x) > 0` and its imaginary part on `Λ × Λ` is `-2 B`. -/
def ofRiemann (R : ComplexRiemannForm Λ) : ThetaForm Λ where
  toFun x y := 2 * ((R.realForm x (I • y) : ℂ) - I * (R.realForm x y : ℂ))
  map_add_left' x y z := by
    simp only [map_add, LinearMap.add_apply, ofReal_add]
    ring
  map_smul_left' c x y := by
    have hc : c • x = c.re • x + c.im • (I • x) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, re_add_im]
    rw [hc]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ofReal_add, ofReal_mul, R.complex_invariant, R.realForm_I_smul_left, ofReal_neg]
    conv_rhs => rw [← re_add_im c]
    ring_nf
    rw [I_sq]
    ring
  conj_symm' x y := by
    simp only [map_mul, map_sub, conj_ofReal, conj_I, map_ofNat]
    rw [R.realForm_swap x y, R.realForm_swap (I • x) y, R.realForm_I_smul_left]
    push_cast
    ring
  re_pos' x hx := by
    have h := R.positive x hx
    simp only [mul_re, sub_re, ofReal_re, I_re, ofReal_im, I_im, sub_im, mul_im]
    norm_num
    exact h
  even_im' u v hu hv := by
    refine ⟨-R.integralForm ⟨u, hu⟩ ⟨v, hv⟩, ?_⟩
    have h := R.integral_agreement ⟨u, hu⟩ ⟨v, hv⟩
    simp only at h
    simp only [mul_im, sub_im, ofReal_im, mul_re, I_re, I_im, ofReal_re, sub_re]
    norm_num
    rw [h]

theorem ofRiemann_apply (R : ComplexRiemannForm Λ) (x y : Fin d → ℂ) :
    ofRiemann R x y = 2 * ((R.realForm x (I • y) : ℂ) - I * (R.realForm x y : ℂ)) := rfl

end ThetaForm

end Langlands.AbelianScheme
