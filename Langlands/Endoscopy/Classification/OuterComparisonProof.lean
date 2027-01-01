import Langlands.Endoscopy.Classification.OuterComparison
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.LinearCombination

/-! # Moving determinants and ordered weights for the outer line -/
noncomputable section
namespace Langlands.Endoscopy.Classification.OuterLine
open Matrix
universe u
variable {F : Type u} [Field F]

theorem skew (h d x y z t : F) :
    (tangent h d x y z t)ᵀ * form F + form F * tangent h d x y z t = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangent, form, mul_apply, Fin.sum_univ_four]

theorem exhaust [CharZero F] (X : Mat F) (h : Xᵀ * form F + form F * X = 0) :
    X = tangent (X 0 0) (X 1 1) (X 0 1) (X 0 2) (X 1 0) (X 2 0) := by
  have e (i j : Fin 4) := congrFun (congrFun h i) j
  have a := e 0 0
  have b := e 1 1
  have c := e 2 2
  have d := e 3 3
  have g := e 0 1
  have k := e 0 2
  have l := e 0 3
  have m := e 1 2
  have n := e 1 3
  have p := e 2 3
  simp [form, mul_apply, vecMul, dotProduct, Fin.sum_univ_four] at a b c d g k l m n p
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangent]
  · exact d
  · exact c
  · linear_combination p
  · exact b
  · linear_combination m
  · linear_combination n
  · exact a
  · linear_combination g
  · linear_combination k
  · linear_combination l

theorem tangent_action (a u : Fˣ) (h d x y z t : F) :
    point a u * tangent h d x y z t =
      tangent h (-d) ((a : F) * (u : F)⁻¹ * y) ((a : F) * (u : F) * x)
        ((a : F)⁻¹ * (u : F) * t) ((a : F)⁻¹ * (u : F)⁻¹ * z) * point a u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangent, point, mul_apply, Fin.sum_univ_four] <;>
    field_simp

theorem target_action (a : Fˣ) (h x y : F) :
    target a * traceless h x y =
    traceless h ((a : F)^2 * x) (((a : F)⁻¹)^2 * y) * target a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [target, traceless, mul_apply, Fin.sum_univ_two] <;>
    field_simp

theorem displacement_det (a u : Fˣ) : (displacement a u).det = 1 - (a : F)^2 := by
  simp [displacement, det_fin_two]
  field_simp

theorem moving (a u : Fˣ) : sourceDet a u = 2 * targetDet a := by
  simp only [sourceDet, displacement_det, targetDet, Units.val_inv_eq_inv_val]
  ring

theorem regular {a : Fˣ} (ha : (a : F)^2 ≠ 1) : targetDet a ≠ 0 := by
  exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha))
    (sub_ne_zero.mpr (Ne.symm (by simpa [inv_pow] using ha)))

theorem half_ratio (v : AbsoluteValue F ℝ) {a : Fˣ} (ha : (a : F)^2 ≠ 1) (u : Fˣ) :
    Real.sqrt (v (sourceDet a u)) / Real.sqrt (v (targetDet a)) = Real.sqrt (v 2) := by
  rw [moving, map_mul, Real.sqrt_mul (v.nonneg _), mul_div_cancel_right₀]
  exact (Real.sqrt_pos.mpr (v.pos (regular ha))).ne'

theorem centralizer_iff [CharZero F] {a u : Fˣ} {g : Mat F} (ha : (a : F)^2 ≠ 1) :
    (gᵀ * form F * g = form F ∧ g.det = 1 ∧ point a u * g = g * point a u) ↔
      ∃ z r : Fˣ, r^2 = 1 ∧ g = torus z r := by
  constructor
  · rintro ⟨ho,hd,h⟩
    obtain ⟨h01,h02,h03,h10,h13,h20,h23,h30,h31,h32⟩ := centralizer ha h
    have e := congrFun (congrFun ho 0) 3
    have f := congrFun (congrFun ho 1) 2
    simp [form, mul_apply, Fin.sum_univ_four, h01,h02,h03,h10,h13,h20,h23,h30,h31,h32]
      at e f
    rw [det_succ_row_zero, Fin.sum_univ_four] at hd
    simp [det_fin_three, Fin.succAbove, h01,h02,h03,h10,h13,h20,h23,h30,h31,h32] at hd
    have det : g 1 1 * g 2 2 - g 1 2 * g 2 1 = 1 := by
      linear_combination hd - (g 1 1 * g 2 2 - g 1 2 * g 2 1) * e
    have prod : g 1 2 * g 2 1 = 0 := by linear_combination (f - det) / 2
    have h11 := congrFun (congrFun h 1) 1
    have h12 := congrFun (congrFun h 1) 2
    simp [point, mul_apply, Fin.sum_univ_four] at h11 h12
    have off : g 1 2 = 0 ∧ g 2 1 = 0 := by
      rcases mul_eq_zero.mp prod with q | q
      · simp [q] at h11
        exact ⟨q,h11⟩
      · simp [q] at h11
        exact ⟨h11,q⟩
    have diag : g 2 2 = g 1 1 := mul_left_cancel₀ u.ne_zero
      (h12.trans (mul_comm _ _))
    rw [prod, sub_zero, diag] at det
    have h0 : g 0 0 ≠ 0 := by intro h0; simp [h0] at e
    have h1 : g 1 1 ≠ 0 := by intro h1; simp [h1] at det
    have a0 : g 3 3 = (g 0 0)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
    have a1 : g 2 2 = (g 1 1)⁻¹ := diag.trans (inv_eq_of_mul_eq_one_right det).symm
    refine ⟨Units.mk0 _ h0,Units.mk0 _ h1,Units.ext (by simpa [pow_two] using det),?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [torus, diagonal, h01,h02,h03,h10,h13,h20,h23,h30,h31,h32,off.1,off.2,a0,a1]
  · rintro ⟨z,r,hr,rfl⟩
    refine ⟨torus_form _ _,torus_det _ _,?_⟩
    have hi : r⁻¹ = r := inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus, point, hi, mul_comm]

/-- Here ρ is the absolute character on the split Levi torus. The quotient
by squares in the middle coordinate is independent of the central line. -/
theorem on_line (ρ : Fˣ × Fˣ →* ℂˣ) (hq : ∀ r, ρ (1,r^2) = 1)
    (c kG kL : ℂˣ) (z a u r : Fˣ) (n : ℕ) :
    let D := fun b t => c * ρ (b,t)
    kG * D (z^n * a) (r^2 * u) = ρ (z,1)^n * (kG / kL) * (kL * D a u) ∧
    kG = (kG / kL) * kL := by
  intro D
  have h : (z^n * a, r^2 * u) = (z, (1 : Fˣ))^n * (1,r^2) * (a,u) := by
    ext <;> simp
  refine ⟨?_,(div_mul_cancel _ _).symm⟩
  dsimp [D]
  rw [h, map_mul, map_mul, map_pow, hq, mul_one, mul_assoc (ρ (z,1)^n),
    ← mul_assoc (kG / kL), div_mul_cancel]
  ac_rfl

theorem outerComparison : OuterComparisonStatement.{u} := by
  intro F _ _ a u
  refine ⟨fun X => ⟨fun h => ⟨_,_,_,_,_,_,exhaust X h⟩, ?_⟩, tangent_action a u,
    target_action a, moving a u, fun ha => ⟨regular ha,fun v => half_ratio v ha u,
      fun _ => centralizer_iff ha⟩, ?_⟩
  · rintro ⟨h,d,x,y,z,t,rfl⟩
    exact skew h d x y z t
  intro ρ hq cG cL kG kL b v z r n G L A
  have adjust : A * L a u = G a u := by
    dsimp [A,L,G]
    rw [mul_div_mul_right_eq_div, ← mul_assoc, div_mul_cancel]
  rw [adjust]
  refine ⟨⟨?_,(div_mul_cancel _ _).symm⟩,on_line ρ hq cG kG kL z a u r n⟩
  have e : (a,r^2 * u) = ((1 : Fˣ),r^2) * (a,u) := by simp
  dsimp [G]
  rw [e, map_mul, hq, one_mul, ← mul_assoc (kL / kG), div_mul_cancel]

end Langlands.Endoscopy.Classification.OuterLine
