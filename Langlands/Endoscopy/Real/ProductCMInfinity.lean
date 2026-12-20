import Langlands.Endoscopy.Real.ProductCMFamily
import Langlands.Global.Arithmetic.HarrisDatumArchimedean
import Langlands.Weil.ArchimedeanRepresentation

/-! # The upper inducing character at complex places -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.HarrisDatum Global.InfinityType
  Weil.Archimedean NumberField.InfinitePlace.Completion
open NumberField (IsCMField IsTotallyComplex IsTotallyReal)

universe u w
variable {E : Type u} [Field E] [NumberField E] [IsCMField E]
  (v : InfinitePlace E) (χ : HeckeCharacter E)

/-- The upper local character transported via the chosen complex embedding. -/
def complexComponent : ComplexWeil →ₜ* ℂˣ :=
  let h := IsTotallyComplex.isComplex v
  let e := (ringEquivComplexOfIsComplex h).symm
  let f : ℂˣ →ₜ* v.Completionˣ := {
    toMonoidHom := Units.map e.toMonoidHom
    continuous_toFun := (isometryEquivComplexOfIsComplex h).symm.continuous.units_map _ }
  (χ.infiniteComponent v).comp f

namespace Realized

variable {χ} {m : InfinitePlace E → ℕ} {B : Axis E} (h : Realized m B χ)
include h

theorem component (z : ComplexWeil) : complexComponent v χ z = (z / star z) ^ m v := by
  let e := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
  let y := Units.map e.symm.toMonoidHom z
  have he : coordinate v (single v y) = z := by
    apply Units.ext
    rw [coordinate_single_self]
    exact e.apply_symm_apply (z : ℂ)
  change χ.infiniteComponent v y = _
  rw [infiniteComponent_eq_atInfinity, h.infinity, angular_apply,
    Finset.prod_eq_single_of_mem v (Finset.mem_univ v), he]
  intro w _ hw
  rw [coordinate_single_ne hw]
  simp

theorem component_star (z : ComplexWeil) :
    complexComponent v χ (star z) = (complexComponent v χ z)⁻¹ := by
  rw [h.component, h.component, star_star, ← inv_pow, inv_div]

theorem component_neg_one : complexComponent v χ (-1) = 1 := by
  rw [h.component]
  rw [show star (-1 : ComplexWeil) = -1 from Units.ext (by simp), div_self', one_pow]

theorem component_matrix (z : ComplexWeil) :
    (complexComponent v χ z : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (2 * m v) := by
  rw [h.component, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.coe_star, pow_mul]
  congr 1
  rw [div_pow, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  rw [sq, mul_div_mul_left _ _ z.ne_zero]
  rfl

/-- At any positive angular weight the local character has infinite order. -/
theorem component_pow_ne_one (hv : 0 < m v) {n : ℕ} (hn : 0 < n) :
    (complexComponent v χ) ^ n ≠ 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (Nat.mul_pos hv hn)
  have h0 : z ≠ 0 := fun he => by
    rw [he, zero_pow (Nat.mul_pos hv hn).ne'] at hz
    exact Complex.I_ne_zero hz.symm
  intro hc
  have he := DFunLike.congr_fun hc (Units.mk0 z h0)
  rw [ContinuousMonoidHom.pow_apply, h.component, ← pow_mul, div_pow, ← star_pow] at he
  have hh := congrArg (fun x : ℂˣ => (x : ℂ)) he
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.coe_star] at hh
  change z ^ (m v * n) / star (z ^ (m v * n)) = (1 : ℂ) at hh
  rw [hz, Complex.star_def, Complex.conj_I, div_eq_one_iff_eq (neg_ne_zero.mpr Complex.I_ne_zero)] at hh
  exact Complex.I_ne_zero (by linear_combination hh / 2)

theorem pow_ne_one (hv : 0 < m v) {n : ℕ} (hn : 0 < n) : χ ^ n ≠ 1 := by
  intro he
  apply h.component_pow_ne_one v hv hn
  apply ContinuousMonoidHom.ext
  intro z
  rw [ContinuousMonoidHom.pow_apply]
  let e := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)
  let y := Units.map e.symm.toMonoidHom z
  change χ (infiniteClassInclusion E v y) ^ n = 1
  rw [← ContinuousMonoidHom.pow_apply, he]
  rfl

theorem not_invariant (hv : 0 < m v) :
    ¬ ∀ x, χ (ideleClassComplexConj x) = χ x := by
  intro hi
  apply h.pow_ne_one v hv (n := 2) (by decide)
  apply ContinuousMonoidHom.ext
  intro x
  have he := (h.conjugate x).symm.trans (hi x)
  rw [ContinuousMonoidHom.pow_apply, sq]
  exact (congrArg (fun z => z * χ x) he.symm).trans (inv_mul_cancel _)

end Realized

variable {K : Type u} [Field K] [NumberField K] [IsTotallyReal K]
  {s : Shape} {D : RealData.{w} s} (P : Problem D) (u₀ : InfinitePlace K)
  (e : InfinitePlace E ≃ InfinitePlace K) (n : ℕ) (i : Orthogonal s)

omit [IsCMField E] [NumberField E] [IsTotallyReal K] [NumberField K] in
theorem twice_exponents :
    2 * exponents P u₀ e n i.1 v =
      if e v = u₀ then P.initial i.1 else P.scaled n i.1 := by
  unfold exponents
  split
  · have hi := P.atDistinguished.weights i.1
    rw [i.2] at hi
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hi.2)
  · obtain ⟨_, hx⟩ := P.base
    have hi := hx.weights i.1
    rw [i.2] at hi
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hi.2) n)

omit [IsCMField E] [NumberField E] [IsTotallyReal K] [NumberField K] in
theorem exponents_pos :
    0 < exponents P u₀ e n i.1 (e.symm u₀) := by
  have hi := P.atDistinguished.weights i.1
  rw [i.2, Kind.Weight] at hi
  have he := twice_exponents (e.symm u₀) P u₀ e n i
  rw [e.apply_symm_apply, ite_eq_left rfl] at he
  omega

omit [IsTotallyReal K] [NumberField K] in
theorem Realized.regular {B : Axis E} {χ : HeckeCharacter E}
    (h : Realized (exponents P u₀ e n i.1) B χ) :
    ¬ ∀ x, χ (ideleClassComplexConj x) = χ x :=
  h.not_invariant _ (exponents_pos P u₀ e n i)

end Langlands.Endoscopy.Real.ProductGlobalization.CM
