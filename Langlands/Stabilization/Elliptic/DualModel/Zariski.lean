import Langlands.Group.AlgebraicMatrixPowers
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Polynomial equations in entries and inverse entries -/

noncomputable section

open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

variable {n : ℕ}

/-- The generic matrix with polynomial entries. -/
abbrev genericEntries : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (i, j)

/-- The generic determinant. -/
abbrev genericDet : MvPolynomial (Fin n × Fin n) ℂ := (genericEntries (n := n)).det

/-- The localization of the polynomial ring at the generic determinant. -/
abbrev DetLocalization := Localization.Away (genericDet (n := n))

/-- Entries and inverse entries in the localization at the generic determinant. -/
def coordinateLocalization :
    MvPolynomial (Coordinate (Fin n)) ℂ →ₐ[ℂ] DetLocalization (n := n) :=
  MvPolynomial.aeval fun c => match c with
    | .entry i j =>
        algebraMap (MvPolynomial (Fin n × Fin n) ℂ) (DetLocalization (n := n)) (MvPolynomial.X (i, j))
    | .inverseEntry i j =>
        algebraMap (MvPolynomial (Fin n × Fin n) ℂ) (DetLocalization (n := n))
          ((genericEntries (n := n)).adjugate i j) *
        IsLocalization.Away.invSelf (genericDet (n := n))

theorem eval_mapMatrix_genericEntries (y : GL (Fin n) ℂ) :
    (MvPolynomial.eval fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2).mapMatrix
      (genericEntries (n := n)) = (y : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [genericEntries]

theorem eval_genericDet (y : GL (Fin n) ℂ) :
    MvPolynomial.eval (fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) (genericDet (n := n)) =
      (y : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [genericDet, RingHom.map_det, eval_mapMatrix_genericEntries]

/-- Evaluation of the localization at an invertible matrix. -/
def evalLocalization (y : GL (Fin n) ℂ) : DetLocalization (n := n) →+* ℂ :=
  IsLocalization.Away.lift (genericDet (n := n))
    (g := (MvPolynomial.eval fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)) (by
      rw [eval_genericDet]
      exact (Matrix.isUnit_det_of_invertible _))

theorem evalLocalization_algebraMap (y : GL (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    evalLocalization y (algebraMap _ _ p) =
      MvPolynomial.eval (fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p :=
  IsLocalization.Away.lift_eq _ _ p

theorem evalLocalization_invSelf (y : GL (Fin n) ℂ) :
    evalLocalization y (IsLocalization.Away.invSelf (genericDet (n := n))) =
      ((y : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ := by
  have h := congrArg (evalLocalization y)
    (IsLocalization.Away.mul_invSelf (S := DetLocalization (n := n)) (genericDet (n := n)))
  rw [map_mul, evalLocalization_algebraMap, map_one, eval_genericDet] at h
  exact eq_inv_of_mul_eq_one_right h

theorem evalLocalization_coordinateLocalization (y : GL (Fin n) ℂ)
    (s : MvPolynomial (Coordinate (Fin n)) ℂ) :
    evalLocalization y (coordinateLocalization s) = MvPolynomial.eval (values y) s := by
  have h : (evalLocalization y).comp (coordinateLocalization (n := n)).toRingHom =
      MvPolynomial.eval (values y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change evalLocalization y (coordinateLocalization (MvPolynomial.C a)) = _
      rw [MvPolynomial.eval_C, coordinateLocalization, MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n × Fin n) ℂ),
        evalLocalization_algebraMap, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    · intro c
      change evalLocalization y (coordinateLocalization (MvPolynomial.X c)) = _
      rw [MvPolynomial.eval_X, coordinateLocalization, MvPolynomial.aeval_X]
      cases c with
      | entry i j =>
        change evalLocalization y (algebraMap _ _ (MvPolynomial.X (i, j))) = _
        rw [evalLocalization_algebraMap, MvPolynomial.eval_X]
        rfl
      | inverseEntry i j =>
        change evalLocalization y (algebraMap _ _ ((genericEntries (n := n)).adjugate i j) *
          IsLocalization.Away.invSelf (genericDet (n := n))) = _
        rw [map_mul, evalLocalization_algebraMap, evalLocalization_invSelf]
        have hadj := congrFun (congrFun (RingHom.map_adjugate
          (MvPolynomial.eval fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)
          (genericEntries (n := n))) i) j
        rw [eval_mapMatrix_genericEntries] at hadj
        change _ = ((y⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j
        rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
          Ring.inverse_eq_inv', mul_comm]
        exact congrArg _ hadj
  exact congrArg (fun f => f s) h

/-- A subgroup of `GL_n(ℂ)` cut out by polynomials in entries and inverse entries is cut out by
polynomials in the entries alone. -/
theorem mem_of_forall_entryPolynomial {H : Subgroup (GL (Fin n) ℂ)} (hH : IsPolynomiallyDefined H)
    (x : GL (Fin n) ℂ)
    (hx : ∀ p : MvPolynomial (Fin n × Fin n) ℂ,
      (∀ y ∈ H, MvPolynomial.eval (fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p = 0) →
        MvPolynomial.eval (fun ij => (x : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p = 0) :
    x ∈ H := by
  obtain ⟨S, hS⟩ := hH
  rw [hS]
  intro s hs
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ :=
    IsLocalization.surj (Submonoid.powers (genericDet (n := n))) (coordinateLocalization s)
  have key (y : GL (Fin n) ℂ) :
      MvPolynomial.eval (values y) s * (y : Matrix (Fin n) (Fin n) ℂ).det ^ k =
        MvPolynomial.eval (fun ij => (y : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) r := by
    have h := congrArg (evalLocalization y) hr
    simp only [map_mul, map_pow, evalLocalization_coordinateLocalization,
      evalLocalization_algebraMap] at h
    rw [← h, eval_genericDet]
  have hr0 : MvPolynomial.eval (fun ij => (x : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) r = 0 := by
    apply hx
    intro y hy
    rw [← key, (hS y).mp hy s hs, zero_mul]
  rw [← key] at hr0
  have hdet : (x : Matrix (Fin n) (Fin n) ℂ).det ^ k ≠ 0 :=
    pow_ne_zero _ (Matrix.isUnit_det_of_invertible _).ne_zero
  exact (mul_eq_zero.mp hr0).resolve_right hdet

end Langlands.Stabilization.Elliptic.DualModelConstruction
