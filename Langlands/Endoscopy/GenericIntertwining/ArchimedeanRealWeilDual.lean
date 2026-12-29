import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLTranspose
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealWeilTwist
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # The dual matrix on the real Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter Langlands.LocalFactor.Archimedean
  Langlands.RealReductive Langlands.Archimedean
open scoped _root_.Matrix

universe w
variable {n : ℕ} {ds : List RealBlock} {π : HilbertRepresentation.{0,w} (GL (Fin n) ℝ)}
  {φ : LRep .archimedean RealWeil n}

/-- The invariant pairing after selecting the positive weight on an induced plane.
The value at minus one accounts for the square of the nonidentity component lift. -/
def realPlaneDuality (d : ComplexCharacterData) : (ℂ × ℂ) ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ) :=
  let u : ℂ ≃ₗ[ℂ] ℂ := LinearEquiv.smulOfUnit (d.character (-1))
  let e := (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
  ((LinearEquiv.prodComm ℂ ℂ ℂ).trans ((u.trans e).prodCongr e)).trans
    (Module.dualProdDualEquivDual ℂ ℂ ℂ)

theorem realPlaneDuality_apply (d : ComplexCharacterData) (x y : ℂ × ℂ) :
    realPlaneDuality d x y = y.1 * ((d.character (-1) : ℂ) * x.2) + y.2 * x.1 := rfl

theorem realPlaneDuality_invariant (d : ComplexCharacterData)
    (g : RealWeil) (x y : ℂ × ℂ) :
    realPlaneDuality d (twoDimensionalAction d.inverse.conj.character g x)
      (twoDimensionalAction d.character g y) = realPlaneDuality d x y := by
  have cancel (u : ℂˣ) (b c : ℂ) :
      (u : ℂ) * b * (((u⁻¹ : ℂˣ) : ℂ) * c) = b * c := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  have hc (z : ComplexWeil) : d.inverse.conj.character z = (d.character (star z))⁻¹ := rfl
  rw [realPlaneDuality_apply, realPlaneDuality_apply, twoDimensionalAction_apply,
    twoDimensionalAction_apply]
  have hneg : star (-1 : ComplexWeil) = -1 := by
    apply Units.ext
    simp
  simp only [hc, star_star, hneg]
  split
  · simp only
    rw [← mul_assoc _ _ x.1, mul_left_comm (↑(d.character (-1)) : ℂ),
      Units.mul_inv, mul_one, cancel, mul_assoc _ _ y.1, cancel,
      mul_comm (↑(d.character (-1)) : ℂ) y.1, mul_assoc, add_comm]
  · simp only
    rw [mul_left_comm (↑(d.character (-1)) : ℂ), cancel, cancel]

private theorem block_duality (d : RealBlock) :
    ∃ T : (realPositiveDual d).representation.val.obj ≃ₗ[ℂ]
        Module.Dual ℂ d.representation.val.obj,
      ∀ g x y, T ((realPositiveDual d).representation.val.representation g x)
        (d.representation.val.representation g y) = T x y := by
  cases d with
  | character c =>
    refine ⟨(LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm, fun g x y => ?_⟩
    let u := c.character (RealWeil.abelianCoordinate g)
    let a : ℂ := x
    let b : ℂ := y
    change (u : ℂ) * b * (((u⁻¹ : ℂˣ) : ℂ) * a) = b * a
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  | induced c => exact ⟨realPlaneDuality c, realPlaneDuality_invariant c⟩

theorem realModel_duality (ds : List RealBlock) :
    ∃ T : (realModel (ds.map realPositiveDual)).val.obj ≃ₗ[ℂ]
        Module.Dual ℂ (realModel ds).val.obj,
      ∀ g x y, T ((realModel (ds.map realPositiveDual)).val.representation g x)
        ((realModel ds).val.representation g y) = T x y := by
  induction ds with
  | nil => exact ⟨dotProductEquiv ℂ (Fin 0), fun _ _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨A, hA⟩ := block_duality d
    obtain ⟨B, hB⟩ := ih
    refine ⟨(A.prodCongr B).trans (Module.dualProdDualEquivDual ℂ _ _), fun g x y => ?_⟩
    exact congrArg₂ (· + ·) (hA g x.1 y.1) (hB g x.2 y.2)

theorem realWeilMatrix_duality (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ f : (realModel (ds.map realPositiveDual)).val.obj ≃ₗ[ℂ] (Fin n → ℂ),
      ∀ g, (realWeilMatrix _ f g).val = ((realWeilMatrix ds e g)⁻¹).valᵀ := by
  obtain ⟨T, hT⟩ := realModel_duality ds
  let f := (T.trans e.symm.dualMap).trans (dotProductEquiv ℂ (Fin n)).symm
  have hf (x) (y : Fin n → ℂ) : f x ⬝ᵥ y = T x (e.symm y) := by
    change dotProductEquiv ℂ (Fin n) (f x) y = _
    rw [show f x = (dotProductEquiv ℂ (Fin n)).symm (e.symm.dualMap (T x)) from rfl,
      LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨f, fun g => ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  apply (dotProductEquiv ℂ (Fin n)).injective
  apply LinearMap.ext
  intro y
  rw [← map_inv]
  change (Matrix.GeneralLinearGroup.toLin (realWeilMatrix _ f g)).val v ⬝ᵥ y =
    ((realWeilMatrix ds e g⁻¹).valᵀ *ᵥ v) ⬝ᵥ y
  rw [dotProduct_comm ((realWeilMatrix ds e g⁻¹).valᵀ *ᵥ v) y,
    Matrix.dotProduct_transpose_mulVec]
  change (Matrix.GeneralLinearGroup.toLin (realWeilMatrix _ f g)).val v ⬝ᵥ y =
    v ⬝ᵥ (Matrix.GeneralLinearGroup.toLin (realWeilMatrix ds e g⁻¹)).val y
  rw [realWeilMatrix_apply, realWeilMatrix_apply, hf]
  have hh := hT g (f.symm v) ((realModel ds).val.representation g⁻¹ (e.symm y))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hh
  have h₂ := hf (f.symm v) (e ((realModel ds).val.representation g⁻¹ (e.symm y)))
  rw [f.apply_symm_apply, e.symm_apply_apply] at h₂
  exact hh.trans h₂.symm

theorem IsRealMatrixParameter.transpose (h : IsRealMatrixParameter π φ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    (∃ ψ, IsRealMatrixParameter ((realTranspose n).change π) ψ) ∧
    ∀ ψ, IsRealMatrixParameter ((realTranspose n).change π) ψ →
      ∃ a : ComplexGL n, ∀ g, (ψ.val g).val =
        a.val * ((φ.val g)⁻¹).valᵀ * (a⁻¹).val := by
  obtain ⟨ds, e, hd, hb, he⟩ := h
  have ht := hd.transpose hu hi hb
  have hz := hb.positiveDual
  refine ⟨exists_realMatrixParameter ⟨_, ht, hz⟩, ?_⟩
  rintro ψ ⟨es, f, hd', _, hf⟩
  obtain ⟨E, hE⟩ := realWeilMatrix_duality e
  obtain ⟨a, ha⟩ := realWeilMatrix_perm (ht.perm hd' hz) E f
  refine ⟨a, fun g => ?_⟩
  rw [hf, he, ha, Units.val_mul, Units.val_mul, hE]

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
