import Langlands.Endoscopy.Real.ProductRealRotationMixed

/-! # The discriminant on maps between the two rotation blocks -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

variable {ι : Type*} (u : ι → ℤˣ) (t : ι → ℂˣ)

abbrev Entry := (Pos u × Bool) × (Neg u × Bool)

/-- The two eigenvalues of a single plane in isotropic coordinates. -/
def axisValue (z : ℂˣ) (a : Bool) : ℂˣ := if a then z⁻¹ else z

def entryValue (e : Entry u) : ℂ :=
  (axisValue (t e.1.1) e.1.2 / axisValue (t e.2.1) e.2.2).val

/-- Action on maps from the negative block to the positive block, using
uncurried rectangular matrices in isotropic coordinates. -/
def mixedAction : Module.End ℂ (Entry u → ℂ) where
  toFun X e := entryValue u t e * X e
  map_add' X Y := by ext e; simp [mul_add]
  map_smul' c X := by ext e; simp [mul_left_comm]

variable [Fintype ι]

theorem mixedAction_matrix (X : Entry u → ℂ) :
    Matrix.of (fun i j => mixedAction u t X (i,j)) =
      Matrix.diagonal (fun i : Pos u × Bool => (axisValue (t i.1) i.2).val) *
      Matrix.of (fun i j => X (i,j)) *
      Matrix.diagonal (fun j : Neg u × Bool => ((axisValue (t j.1) j.2)⁻¹).val) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.of_apply,mixedAction,LinearMap.coe_mk,AddHom.coe_mk,entryValue,
    div_eq_mul_inv,Units.val_mul,mul_right_comm]

/-- Determinant of one minus the mixed action. -/
def mixedDisc : ℂ := LinearMap.det (1 - mixedAction u t)

theorem mixedDisc_product : mixedDisc u t = ∏ e, (1 - entryValue u t e) := by
  have he : LinearMap.toMatrix' (1 - mixedAction u t) =
      Matrix.diagonal (fun e => 1 - entryValue u t e) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [LinearMap.toMatrix'_apply,mixedAction]
    · simp [LinearMap.toMatrix'_apply,mixedAction,Pi.single_apply,h]
  rw [mixedDisc,← LinearMap.det_toMatrix',he,Matrix.det_diagonal]

omit [Fintype ι] in
private theorem pair_product (ht : ∀ i, star (t i) = (t i)⁻¹) (i : Pos u) (j : Neg u) :
    (∏ a, ∏ b, (1 - entryValue u t ((i,a),j,b))) =
      (∏ b, (1 - mixedRoot u t (i,j,b))) * star (∏ b, (1 - mixedRoot u t (i,j,b))) := by
  simp only [Fintype.prod_bool,entryValue,axisValue,mixedRoot,Bool.false_eq_true,ite_false,
    ite_true,star_mul,star_sub,star_one,← Units.coe_star,star_inv,ht,
    div_eq_mul_inv,mul_inv,inv_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem mixedDisc_eq (ht : ∀ i, star (t i) = (t i)⁻¹) :
    mixedDisc u t = mixedDenominator u t * star (mixedDenominator u t) := by
  rw [mixedDisc_product]
  unfold mixedDenominator EllipticDiscriminant.denominator Entry
  simp only [Fintype.prod_prod_type]
  rw [star_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_comm,star_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => pair_product u t ht i j

theorem mixedDisc_circle (l : ι → Circle) :
    mixedDisc u (Circle.toUnits ∘ l) = mixedDenominator u (Circle.toUnits ∘ l) *
      star (mixedDenominator u (Circle.toUnits ∘ l)) := by
  apply mixedDisc_eq
  intro i
  rw [Function.comp_apply,← map_inv]
  exact Units.ext (Circle.coe_inv_eq_conj (l i)).symm

/-- The shift has norm one, so the mixed determinant is the squared absolute
value of the product of mixed trace differences. -/
theorem mixedDisc_cross (ht : ∀ i, star (t i) = (t i)⁻¹) :
    mixedDisc u t = cross u t * star (cross u t) := by
  have hs : star (mixedShift u t) = (mixedShift u t)⁻¹ := by
    simp only [mixedShift,star_prod,ht,Finset.prod_inv_distrib]
  rw [mixedDisc_eq u t ht,← mixedDenominator_mul_shift,star_mul,← Units.coe_star,hs,
    mul_assoc,← mul_assoc (mixedShift u t : ℂ),← Units.val_mul,mul_inv_cancel,
    Units.val_one,one_mul]

theorem deltaIV_mixedDisc (ht : ∀ i, star (t i) = (t i)⁻¹) :
    EllipticDiscriminant.deltaIV (mixedDisc u t) = (‖cross u t‖ : ℂ) := by
  rw [mixedDisc_cross u t ht,EllipticDiscriminant.deltaIV_mul_star]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
