import Langlands.Endoscopy.Real.ProductRealBased
import Langlands.Endoscopy.Real.ProductTorusDescent
import Langlands.Endoscopy.Real.RealOddBlocksStatement

/-! # The ordinary compact circle and real Weil cocycles -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Weil.Archimedean RealWeil

/-- The dual coordinate of a compact circle has the inversion action. -/
structure CircleCocycle where
  val : RealWeil → ℂˣ
  continuous : Continuous val
  mul (u v : RealWeil) : val (u * v) = val u * (if u.parity then (val v)⁻¹ else val v)

namespace CircleCocycle

variable (c d : CircleCocycle)

/-- Restriction to the complex Weil group. -/
def res : ComplexWeil →ₜ* ℂˣ where
  toFun z := c.val (ofComplex z)
  map_one' := by
    have h := c.mul 1 1
    simpa [show (1 : RealWeil).parity = false from rfl] using h.symm
  map_mul' z y := by rw [map_mul, c.mul]; rfl
  continuous_toFun := c.continuous.comp ofComplex.continuous

theorem res_star (z : ComplexWeil) : c.res (star z) = (c.res z)⁻¹ := by
  have h := congrArg c.val (j_mul_ofComplex z)
  rw [c.mul, c.mul, show j.parity = true from rfl,
    show (ofComplex (star z)).parity = false from rfl, ite_eq_left rfl,
    ite_eq_right (by decide), mul_comm] at h
  exact (mul_right_cancel h).symm

theorem res_neg_one : c.res (-1) = 1 := by
  change c.val (ofComplex (-1)) = 1
  rw [← j_sq, c.mul, show j.parity = true from rfl, ite_eq_left rfl, mul_inv_cancel]

private theorem squareRoot (z : ℂˣ) : ∃ u : ℂˣ, u ^ 2 = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (by decide : 0 < 2)
  have h0 : w ≠ 0 := fun he => z.ne_zero (by rw [← hw, he, zero_pow (by decide)])
  refine ⟨Units.mk0 w h0, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  exact hw

theorem res_fixed (z : ComplexWeil) (hz : star z = z) : c.res z = 1 := by
  obtain ⟨u, rfl⟩ := squareRoot z
  rw [star_pow] at hz
  have hu : c.res (star u) = c.res u := by
    have he := congrArg Units.val hz
    simp only [Units.val_pow_eq_pow_val] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [Units.ext h]
    · rw [show star u = -1 * u from Units.ext (by simpa using h), map_mul, c.res_neg_one, one_mul]
  rw [c.res_star] at hu
  rw [sq, map_mul, ← mul_inv_cancel (c.res u), hu]

private def plane : Plane ℂ where
  σ := Complex.conjAe.toRingEquiv
  invol := star_star
  axis := Units.mk0 Complex.I Complex.I_ne_zero
  neg := Complex.conj_I

private theorem star_circle (z : Circle) : star (Circle.toUnits z) = (Circle.toUnits z)⁻¹ := by
  rw [← map_inv]
  exact Units.ext (Circle.coe_inv_eq_conj z).symm

private def point : Circle →ₜ* plane.torus where
  toFun z := ⟨Circle.toUnits z, by
    change Circle.toUnits z * star (Circle.toUnits z) = 1
    rw [star_circle, mul_inv_cancel]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' z w := Subtype.ext (map_mul _ z w)
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨continuous_subtype_val, ?_⟩) _
    simp only [← map_inv]
    exact (continuous_inv : Continuous fun z : Circle => z⁻¹).subtype_val

/-- The quotient by the fixed field in circle coordinates. -/
def ratio : ComplexWeil →ₜ* Circle where
  toFun z := ⟨((z / star z : ℂˣ) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Units.val_div_eq_div_val, Units.coe_star,
      norm_div, norm_star, div_self (norm_ne_zero_iff.mpr z.ne_zero)]⟩
  map_one' := Circle.ext (by simp)
  map_mul' z w := Circle.ext (by
    change ((z * w / star (z * w) : ℂˣ) : ℂ) =
      ((z / star z : ℂˣ) : ℂ) * ((w / star w : ℂˣ) : ℂ)
    rw [star_mul, mul_comm (star w), mul_div_mul_comm]
    rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Units.continuous_val.comp
      ((continuous_id : Continuous (id : ℂˣ → ℂˣ)).div' continuous_id.star)

theorem ratio_star (z : ComplexWeil) : ratio (star z) = (ratio z)⁻¹ := by
  apply Circle.ext
  change ((star z / star (star z) : ℂˣ) : ℂ) = ((↑(z / star z : ℂˣ) : ℂ))⁻¹
  rw [star_star, ← Units.val_inv_eq_inv_val, inv_div]

theorem ratio_neg_one : ratio (-1) = 1 := by
  apply Circle.ext
  change ((-1 / star (-1) : ℂˣ) : ℂ) = 1
  rw [show star (-1 : ℂˣ) = -1 from Units.ext (by simp), div_self']; rfl

theorem ratio_circle (z : Circle) : ratio (Circle.toUnits z) = z ^ 2 := by
  apply Circle.ext
  change ((Circle.toUnits z / star (Circle.toUnits z) : ℂˣ) : ℂ) = _
  rw [star_circle, div_inv_eq_mul, sq]
  rfl

theorem ratio_surjective : Function.Surjective ratio := by
  intro z
  refine ⟨plane.lift (point z), Circle.ext ?_⟩
  exact congrArg (fun t : plane.torus => (t.val : ℂ)) (plane.ratio_lift (point z))

/-- Descent of the restricted cocycle through `z / conjugate(z)`. -/
def character : Circle →ₜ* ℂˣ :=
  (plane.descend c.res c.res_fixed).comp point

theorem character_ratio (z : ComplexWeil) : c.character (ratio z) = c.res z := by
  have h : point (ratio z) = plane.ratio z := Subtype.ext (Units.ext rfl)
  exact (congrArg (plane.descend c.res c.res_fixed) h).trans (plane.descend_ratio c.res c.res_fixed z)

/-- The representative with value `1` on the chosen lift of conjugation. -/
def ofCharacter (χ : Circle →ₜ* ℂˣ) : CircleCocycle where
  val w := χ (ratio w.complexPart)
  continuous := χ.continuous.comp (ratio.continuous.comp continuous_complexPart)
  mul := by
    rintro ⟨z, b⟩ ⟨y, a⟩
    change χ (ratio (z * (if b then star y else y) * (if b && a then -1 else 1))) =
      χ (ratio z) * (if b then (χ (ratio y))⁻¹ else χ (ratio y))
    rw [map_mul ratio]
    cases b <;> cases a <;> simp [ratio_star, ratio_neg_one]

theorem character_ofCharacter (χ : Circle →ₜ* ℂˣ) : (ofCharacter χ).character = χ := by
  ext z : 1
  obtain ⟨y, rfl⟩ := ratio_surjective z
  rw [character_ratio]
  rfl

theorem expansion (w : RealWeil) :
    c.val w = c.character (ratio w.complexPart) * (if w.parity then c.val j else 1) := by
  rw [character_ratio]
  rcases cases_complex_j w with he | he
  · conv_lhs => rw [he]
    have hp : w.parity = false := congrArg parity he
    rw [hp, ite_eq_right (by decide), mul_one]
    rfl
  · conv_lhs => rw [he, c.mul]
    have hp : w.parity = true := congrArg parity he
    rw [hp, ite_eq_left rfl]
    rfl

/-- Conjugation by a dual torus element has factor `t / w(t)`. -/
def Cohomologous : Prop :=
  ∃ t : ℂˣ, ∀ w : RealWeil, c.val w = (if w.parity then t ^ 2 else 1) * d.val w

theorem cohomologous_iff : c.Cohomologous d ↔ c.character = d.character := by
  constructor
  · rintro ⟨t, ht⟩
    ext z : 1
    obtain ⟨y, rfl⟩ := ratio_surjective z
    rw [character_ratio, character_ratio]
    change c.val (ofComplex y) = d.val (ofComplex y)
    rw [ht, show (ofComplex y).parity = false from rfl, ite_eq_right (by decide), one_mul]
  · intro h
    obtain ⟨t, ht⟩ := squareRoot (c.val j / d.val j)
    refine ⟨t, fun w => ?_⟩
    rw [c.expansion w, d.expansion w, h, ht]
    cases w.parity <;> simp
    exact mul_comm _ _

/-- Every class comes from exactly one continuous character of the circle. -/
theorem existsUnique_character : ∃! χ : Circle →ₜ* ℂˣ, c.Cohomologous (ofCharacter χ) := by
  simp only [cohomologous_iff, character_ofCharacter]
  exact ⟨_, rfl, fun _ h => h.symm⟩

end CircleCocycle

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
