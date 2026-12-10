import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith

/-! # The transverse determinant and the characteristic coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.LinearLieGroup LinearMap Module Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The absolute determinant of an automorphism preserving a nondegenerate form is one. -/
theorem abs_det_eq_one_of_form (L : V ≃ₗ[ℝ] V) (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (hpres : ∀ x y, B (L x) (L y) = B x y) : |L.toLinearMap.det| = 1 := by
  let b := Module.finBasis ℝ V
  have hcomp : B.comp L.toLinearMap L.toLinearMap = B := by
    ext x y
    exact hpres x y
  have hmat := LinearMap.BilinForm.toMatrix_comp b b B L.toLinearMap L.toLinearMap
  rw [hcomp] at hmat
  have hd := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hBne := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB
  have hd' : L.toLinearMap.det ^ 2 = 1 := mul_right_cancel₀ hBne (by
    calc
      L.toLinearMap.det ^ 2 * (B.toMatrix b).det =
          L.toLinearMap.det * (B.toMatrix b).det * L.toLinearMap.det := by ring
      _ = 1 * (B.toMatrix b).det := by rw [← hd, one_mul])
  rw [← sq_abs] at hd'
  nlinarith [abs_nonneg L.toLinearMap.det]

private theorem charpoly_of_vanishes (F : V →ₗ[ℝ] V) (W : Submodule ℝ V)
    (hFW : W ≤ W.comap F) (hF : ∀ x ∈ W, F x = 0) :
    F.charpoly = Polynomial.X ^ finrank ℝ W * (W.mapQ W F hFW).charpoly := by
  apply Polynomial.funext
  intro a
  let E : V →ₗ[ℝ] V := algebraMap ℝ (V →ₗ[ℝ] V) a - F
  have hE : W ≤ W.comap E := by
    intro x hx
    show a • x - F x ∈ W
    rw [hF x hx, sub_zero]
    exact W.smul_mem a hx
  have hEr : E.restrict hE = a • (LinearMap.id : W →ₗ[ℝ] W) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change a • (x : V) - F x = a • (x : V)
    rw [hF x x.2, sub_zero]
  have hEq : W.mapQ W E hE = algebraMap ℝ ((V ⧸ W) →ₗ[ℝ] V ⧸ W) a - W.mapQ W F hFW := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    change W.mkQ (a • x - F x) = a • W.mkQ x - W.mkQ (F x)
    rw [map_sub, map_smul]
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, LinearMap.eval_charpoly,
    LinearMap.eval_charpoly]
  change E.det = _
  rw [LinearMap.det_eq_det_mul_det W E hE, hEr, hEq, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- At the fixed space of a form-preserving automorphism, the nonzero transverse determinant
of `1 - L⁻¹` has the same absolute value as the first characteristic coefficient of `1 - L`. -/
theorem transverseDet_eq_abs_coeff (L : V ≃ₗ[ℝ] V) (W : Submodule ℝ V)
    (hW : ∀ x : V, x ∈ W ↔ L x = x) (B : LinearMap.BilinForm ℝ V)
    (hpos : ∀ x : V, B x x = 0 → x = 0) (hpres : ∀ x y, B (L x) (L y) = B x y)
    (hEW : W ≤ W.comap (LinearMap.id - L.symm.toLinearMap)) :
    |(W.mapQ W (LinearMap.id - L.symm.toLinearMap) hEW).det| =
      |(LinearMap.id - L.toLinearMap).charpoly.coeff (finrank ℝ W)| ∧
      (W.mapQ W (LinearMap.id - L.symm.toLinearMap) hEW).det ≠ 0 := by
  let F : V →ₗ[ℝ] V := LinearMap.id - L.toLinearMap
  let E : V →ₗ[ℝ] V := LinearMap.id - L.symm.toLinearMap
  have hF (x : V) (hx : x ∈ W) : F x = 0 := sub_eq_zero.mpr ((hW x).mp hx).symm
  have hLinv (x : V) (hx : x ∈ W) : L.symm x = x :=
    L.symm_apply_eq.mpr ((hW x).mp hx).symm
  have hFW : W ≤ W.comap F := fun x hx => show F x ∈ W by rw [hF x hx]; exact W.zero_mem
  have hIW : W ≤ W.comap L.symm.toLinearMap := fun x hx => show L.symm x ∈ W by
    rw [hLinv x hx]; exact hx
  let FQ := W.mapQ W F hFW
  let EQ := W.mapQ W E hEW
  let IQ := W.mapQ W L.symm.toLinearMap hIW
  have hFQdet : FQ.det ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    have hx : F x ∈ W := by
      change W.mkQ (F x) = 0 at hq
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hq
      exact hq
    have he : B (F x) (F x) = 0 := by
      change B (x - L x) (F x) = 0
      calc
        _ = B x (F x) - B (L x) (F x) := by rw [map_sub, LinearMap.sub_apply]
        _ = B x (F x) - B (L x) (L (F x)) := by rw [(hW _).mp hx]
        _ = 0 := by rw [hpres, sub_self]
    have hx' : x ∈ W := (hW x).mpr (sub_eq_zero.mp (hpos _ he)).symm
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hcomp : EQ = (-IQ).comp FQ := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    change W.mkQ (E x) = - W.mkQ (L.symm (F x))
    rw [← map_neg]
    congr 1
    change x - L.symm x = - L.symm (x - L x)
    rw [map_sub, L.symm_apply_apply, neg_sub]
  have hLI : L.symm.toLinearMap.restrict hIW = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (hLinv x.val x.2)
  have hIQ : |IQ.det| = 1 := by
    have hBn : B.Nondegenerate := ⟨fun x hx => hpos x (hx x), fun y hy => hpos y (hy y)⟩
    have hdet := abs_det_eq_one_of_form L.symm B hBn (fun x y => by
      simpa only [L.apply_symm_apply] using (hpres (L.symm x) (L.symm y)).symm)
    rw [LinearMap.det_eq_det_mul_det W L.symm.toLinearMap hIW, hLI, LinearMap.det_id, one_mul] at hdet
    exact hdet
  have hEQ : |EQ.det| = |FQ.det| := by
    rw [hcomp, LinearMap.det_comp, abs_mul, ← neg_one_smul ℝ IQ, LinearMap.det_smul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hIQ, one_mul]
  have hc : |F.charpoly.coeff (finrank ℝ W)| = |FQ.det| := by
    have hcoef : (Polynomial.X ^ finrank ℝ W * FQ.charpoly).coeff (finrank ℝ W) =
        FQ.charpoly.coeff 0 := by
      simpa only [zero_add] using Polynomial.coeff_X_pow_mul FQ.charpoly (finrank ℝ W) 0
    rw [charpoly_of_vanishes F W hFW hF]
    change |(Polynomial.X ^ finrank ℝ W * FQ.charpoly).coeff (finrank ℝ W)| = _
    rw [hcoef, Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly,
      map_zero, zero_sub, ← neg_one_smul ℝ FQ, LinearMap.det_smul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |EQ.det| = |F.charpoly.coeff (finrank ℝ W)| ∧ EQ.det ≠ 0
  rw [← abs_ne_zero, hEQ, hc]
  exact ⟨rfl, abs_ne_zero.mpr hFQdet⟩

end Langlands.RealReductive.TwistedWeyl
