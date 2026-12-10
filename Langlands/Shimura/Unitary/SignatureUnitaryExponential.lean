import Langlands.Geometry.Manifold.LinearLieGroup.Basic
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Shimura.Unitary.SignatureProductTraceForm
import Langlands.Shimura.Unitary.SimilitudeArchimedean
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Exponential coordinates on the standard signature unitary group

The Lie algebra is the skew-adjoint part for the signature involution.
In the definite case the matrix and matrix-unit realizations of the compact
unitary group identify this algebra with the usual skew-Hermitian matrices.
-/

open Matrix NormedSpace Langlands.LinearLieGroup
open scoped Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "L" n:max r:max => skewCommutant (signatureAdjoint n r) (1 : M n)

/-- In the neighborhood where the ambient exponential is injective,
unitarity of the exponential forces skew-adjointness of its argument. -/
theorem isExpLieAlgebra_signatureUnitary (n r : ℕ) :
    IsExpLieAlgebra (signatureUnitary n r) (L n r) := by
  let σ := signatureAdjoint n r
  let : NormedAlgebra ℚ (M n) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hσ : Continuous (σ : M n → M n) := σ.linear.continuous_of_finiteDimensional
  refine ⟨fun X hX => ?_, ?_⟩
  · have hs : σ X = -X := hX.1
    change expUnit (M n) X ∈ σ.unitary
    rw [AlgebraInvolution.mem_unitary_iff, coe_expUnit, σ.apply_exp, hs,
      ← exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  · let E := expPartialHomeomorph (M n)
    let S := E.source
    have hS := E.open_source
    have h0 : (0 : M n) ∈ S := zero_mem_expPartialHomeomorph_source _
    refine ⟨S ∩ σ ⁻¹' S ∩ Neg.neg ⁻¹' S,
      (hS.inter (hS.preimage hσ)).inter (hS.preimage continuous_neg),
      ⟨⟨h0, by change σ.linear 0 ∈ S; rwa [map_zero]⟩, by simpa⟩,
      fun X hX => hX.1.1, ?_⟩
    rintro X ⟨⟨_, hσX⟩, hnX⟩ hG
    change expUnit (M n) X ∈ σ.unitary at hG
    rw [AlgebraInvolution.mem_unitary_iff, coe_expUnit] at hG
    have hneginv : exp (-X) * exp X = 1 := by
      rw [← exp_add_of_commute (Commute.refl X).neg_left, neg_add_cancel, exp_zero]
    have he : exp (σ X) = exp (-X) := by
      rw [← σ.apply_exp, ← one_mul (σ (exp X)), ← hneginv, mul_assoc, hG, mul_one]
    exact ⟨E.injOn hσX hnX he, Commute.one_right X⟩

/-- The real part of the multiplication trace on one complex matrix algebra. -/
def matrixRealTraceForm (n : ℕ) : LinearMap.BilinForm ℝ (M n) :=
  (LinearMap.mul ℝ (M n)).compr₂
    (Complex.reCLM.toLinearMap.comp (Matrix.traceLinearMap (Fin n) ℝ ℂ))

theorem matrixRealTraceForm_apply (n : ℕ) (X Y : M n) :
    matrixRealTraceForm n X Y = (Matrix.trace (X * Y)).re := rfl

/-- The trace pairing on the skew-adjoint part is nondegenerate. -/
theorem nondegenerate_matrixRealTraceForm_signature (n r : ℕ) :
    ((matrixRealTraceForm n).restrict (L n r)).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  apply Subtype.ext
  refine eq_zero_of_re_trace_mul_signatureCentralizer r (1 : (M n)ˣ) (1 : ℝˣ)
    (by simpa only [Units.val_one, Matrix.toLin'_one] using Module.End.isSemisimple_id)
    (by simp [AlgebraInvolution.apply_one])
    X.val X.property.1 (Commute.one_right _) fun Y hY _ => ?_
  exact hX ⟨Y, hY, Commute.one_right Y⟩

/-- At definite signature the skew-adjoint part is the usual skew-Hermitian space. -/
theorem signatureSkewCommutant_definite (n : ℕ) :
    L n n = skewAdjoint.submodule ℝ (M n) := by
  ext X
  change (signatureAdjoint n n X = -X ∧ Commute X 1) ↔ star X = -X
  simp [signatureAdjoint_self_apply, Commute.one_right]

/-- The definite signature group in the matrix units is the compact unitary
group realized as a subtype of matrices. -/
def definiteSignatureUnitaryEquiv (n : ℕ) :
    signatureUnitary n n ≃ₜ* unitaryGroup (Fin n) ℂ where
  toFun g := ⟨g.val.val, Matrix.mem_unitaryGroup_iff.mpr (by
    have h := (AlgebraInvolution.mem_unitary_iff (signatureAdjoint n n) g.val).mp g.property
    change g.val.val * signatureAdjoint n n g.val.val = 1 at h
    rwa [signatureAdjoint_self_apply] at h)⟩
  invFun u := ⟨Unitary.toUnits u,
    (AlgebraInvolution.mem_unitary_iff (signatureAdjoint n n) (Unitary.toUnits u)).mpr (by
      change u.val * signatureAdjoint n n u.val = 1
      rw [signatureAdjoint_self_apply]
      exact Matrix.mem_unitaryGroup_iff.mp u.property)⟩
  left_inv g := Subtype.ext (Units.ext rfl)
  right_inv u := Subtype.ext rfl
  map_mul' g h := Subtype.ext rfl
  continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Units.continuous_iff.mpr
    ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩).subtype_mk _

@[simp]
theorem definiteSignatureUnitaryEquiv_val (n : ℕ) (g : signatureUnitary n n) :
    (definiteSignatureUnitaryEquiv n g : M n) = g.val.val := rfl

/-- The exponential of a skew-Hermitian matrix, valued in the compact
unitary group. -/
def unitarySkewExp (n : ℕ) (X : skewAdjoint.submodule ℝ (M n)) :
    unitaryGroup (Fin n) ℂ :=
  definiteSignatureUnitaryEquiv n ((isExpLieAlgebra_signatureUnitary n n).expG
    (Submodule.inclusion (signatureSkewCommutant_definite n).ge X))

@[simp]
theorem unitarySkewExp_val (n : ℕ) (X : skewAdjoint.submodule ℝ (M n)) :
    (unitarySkewExp n X : M n) = exp (X : M n) := rfl

@[simp]
theorem unitarySkewExp_zero (n : ℕ) : unitarySkewExp n 0 = 1 := by
  apply Subtype.ext
  change (unitarySkewExp n 0 : M n) = 1
  rw [unitarySkewExp_val, Submodule.coe_zero, exp_zero]

end

end Langlands.Shimura
