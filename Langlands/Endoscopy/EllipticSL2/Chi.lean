import Langlands.Endoscopy.EllipticSL2.Splitting

/-! # Quadratic χ-data and the root contribution on the relative Weil kernel -/

noncomputable section

open scoped QuadraticAlgebra
open Langlands.LocalClassField

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [Field F] {d : F}

/-- Inclusion of the ground field units into the quadratic algebra units. -/
def scalarUnits (d : F) : Fˣ →* (Extension d)ˣ :=
  Units.map (algebraMap F (Extension d)).toMonoidHom

theorem scalarUnits_val (t : Fˣ) :
    (scalarUnits d t).val = algebraMap F (Extension d) (t : F) := rfl

/-- The map from the relative Weil kernel to the norm-one torus. -/
def hilbertMap (d : F) : (Extension d)ˣ →* Torus d where
  toFun x := ⟨x / star x, by
    rw [MonoidHom.mem_ker, map_div, div_eq_one]
    apply Units.ext
    change Algebra.norm F x.val = Algebra.norm F (star x.val)
    rw [norm_eq, norm_eq, QuadraticAlgebra.norm_star]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    change x * y / star (x * y) = x / star x * (y / star y)
    rw [star_mul', div_mul_div_comm])

theorem hilbertMap_scalarUnits (t : Fˣ) : hilbertMap d (scalarUnits d t) = 1 := by
  apply Subtype.ext
  change scalarUnits d t / star (scalarUnits d t) = 1
  rw [div_eq_one]
  apply Units.ext
  rw [Units.coe_star, scalarUnits_val]
  ext <;> simp

theorem hilbertMap_torus (z : Torus d) : hilbertMap d z.val = z ^ 2 := by
  have he : star z.val = z.val⁻¹ := Units.ext (torus_inv_val z).symm
  apply Subtype.ext
  change z.val / star z.val = z.val ^ 2
  rw [he, div_inv_eq_mul, sq]

variable [Fact (¬ IsSquare d)]

theorem hilbertMap_surjective [CharZero F] : Function.Surjective (hilbertMap d) := by
  intro z
  suffices ∃ x : Extension d, x ≠ 0 ∧ x = z.val.val * star x by
    obtain ⟨x, hx, he⟩ := this
    refine ⟨Units.mk0 x hx, Subtype.ext (Units.ext ?_)⟩
    change (↑(Units.mk0 x hx / star (Units.mk0 x hx)) : Extension d) = z.val.val
    rw [Units.val_div_eq_div_val, Units.coe_star, Units.val_mk0, div_eq_iff (star_ne_zero.mpr hx)]
    exact he
  by_cases hz : z.val.val = -1
  · refine ⟨ω, ?_, ?_⟩
    · intro he
      simpa using congrArg QuadraticAlgebra.im he
    · rw [hz]
      ext <;> simp
  · refine ⟨1 + z.val.val, ?_, ?_⟩
    · rw [add_comm]
      exact fun e => hz (eq_neg_of_add_eq_zero_left e)
    · rw [star_add, star_one, mul_add, mul_one, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        norm_one, map_one, add_comm]

omit [Fact (¬ IsSquare d)] in
theorem hilbertMap_eq_one_iff [CharZero F] (x : (Extension d)ˣ) :
    hilbertMap d x = 1 ↔ ∃ t : Fˣ, scalarUnits d t = x := by
  refine ⟨fun h => ?_, by rintro ⟨t, rfl⟩; exact hilbertMap_scalarUnits t⟩
  have he : x / star x = 1 := congrArg Subtype.val h
  have hs := congrArg (fun y : (Extension d)ˣ => y.val.im) (div_eq_one.mp he)
  change x.val.im = (star x.val).im at hs
  rw [QuadraticAlgebra.im_star] at hs
  have hi : x.val.im = 0 := by linear_combination hs / 2
  have hr : x.val.re ≠ 0 := by
    intro hr
    exact x.ne_zero (QuadraticAlgebra.ext hr hi)
  refine ⟨Units.mk0 x.val.re hr, Units.ext ?_⟩
  rw [scalarUnits_val]
  ext <;> simp [hi]

/-- Algebraic restriction on the character at the root `+2`. -/
def IsChi (d : F) [Fact (¬ IsSquare d)] (χ : (Extension d)ˣ →* ℂˣ) : Prop :=
  ∀ t : Fˣ, (χ (scalarUnits d t) : ℂ) = normSign (Extension d) t

variable {χ : (Extension d)ˣ →* ℂˣ}

theorem IsChi.conjugate (hχ : IsChi d χ) (x : (Extension d)ˣ) : χ (star x) = (χ x)⁻¹ := by
  have he : x * star x = scalarUnits d (Units.map (Algebra.norm F (S := Extension d)) x) := by
    apply Units.ext
    change x.val * star x.val = algebraMap F (Extension d) (Algebra.norm F x.val)
    rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← map_mul, he]
  apply Units.ext
  rw [hχ, normSign]
  exact ite_eq_left (by exact ⟨_, rfl⟩)

/-- The χ-chain on the relative Weil kernel, in the chart in which the positive
root is `2`. -/
def rootParameter (χ : (Extension d)ˣ →* ℂˣ) : (Extension d)ˣ →* ℂˣ := χ ^ 2

/-- The inverse restriction of χ to the norm-one group. -/
def inverseRestriction (χ : (Extension d)ˣ →* ℂˣ) : Torus d →* ℂˣ :=
  (χ.comp (Torus d).subtype)⁻¹

theorem IsChi.parameter (hχ : IsChi d χ) (x : (Extension d)ˣ) :
    rootParameter χ x = χ (hilbertMap d x).val := by
  change χ x ^ 2 = χ (x / star x)
  rw [map_div, hχ.conjugate, div_inv_eq_mul, sq]

theorem IsChi.comparison_iff [CharZero F] (hχ : IsChi d χ) (θ : Torus d →* ℂˣ) :
    (∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) ↔ θ = inverseRestriction χ := by
  have hc : ∀ x, rootParameter χ x * inverseRestriction χ (hilbertMap d x) = 1 := by
    intro x
    rw [hχ.parameter]
    exact mul_inv_cancel _
  refine ⟨fun h => ?_, by rintro rfl; exact hc⟩
  ext z : 1
  obtain ⟨x, rfl⟩ := hilbertMap_surjective z
  exact mul_left_cancel ((h x).trans (hc x).symm)

/-- An unsquared coefficient on the relative Weil kernel cannot give this
comparison with a torus character. -/
theorem IsChi.no_unsquared_comparison (hχ : IsChi d χ) (hl : LocalClasses d)
    (θ : Torus d →* ℂˣ) : ¬ ∀ x, χ x * θ (hilbertMap d x) = 1 := by
  intro h
  obtain ⟨e, he⟩ := hl.1
  obtain ⟨q, hq⟩ := e.surjective (-1)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  specialize h (scalarUnits d t)
  rw [hilbertMap_scalarUnits, map_one, mul_one] at h
  have hc := he t
  rw [hq, ← hχ, h] at hc
  norm_num at hc

end Langlands.Endoscopy.EllipticSL2
