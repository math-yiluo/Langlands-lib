import Langlands.Representation.RealReductive.Vogan.BlockRealInfinitesimalParameter
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction

/-! # The real paired character in ordinary matrix coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.RealReductive
open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open Langlands.Automorphic.ComplexPlaceParameter
open InfinitesimalCharacter ComplexGenericLarge
open LieEnvelopingEquiv (enveloping center)
open private singlePlaceDiagonalCharacter from Langlands.Representation.RealReductive.Vogan.BlockRealInfinitesimalParameter
open private glRealComplexMatrix glRealComplexMatrix_tmul from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
open private blockPairedBasisInverse minusCoefficient plusCoefficient scalarCombination_mul_of_square_one
  permMatrix_mul_self_of_involutive from Langlands.Representation.RealReductive.Vogan.BlockRealParabolicCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped TensorProduct

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => (blockPairedBasisUnit σ hσ)⁻¹

private theorem inversePairing_fixes : ConjFixesCenter (↑U : M) := by
  let P := (1/2 : ℂ) • (1 : M) + (-1/2 : ℂ) • σ.permMatrix ℂ
  have hP : P * P = P := by
    unfold P
    rw [scalarCombination_mul_of_square_one _ (permMatrix_mul_self_of_involutive hσ)]
    norm_num
  have he : (↑U : M) = 1 + (-Complex.I - 1) • P := by
    change blockPairedBasisInverse σ = _
    unfold blockPairedBasisInverse minusCoefficient plusCoefficient P
    rw [smul_add, smul_smul, smul_smul, ← add_assoc,
      show (1 - Complex.I) / 2 = 1 + (-Complex.I - 1) * (1 / 2) by ring,
      show (1 + Complex.I) / 2 = (-Complex.I - 1) * (-1 / 2) by ring, add_smul, one_smul]
  rw [he]
  exact conjFixesCenter_idempotent hP (neg_ne_zero.mpr Complex.I_ne_zero)

/-- The complexified real Lie algebra in ordinary matrix coordinates. -/
abbrev realOrdinaryLieMatrix (n : ℕ) := @glRealComplexMatrix n

theorem realOrdinaryLieMatrix_tmul (z : ℂ) (X : (glReal n).lieAlgebra) :
    realOrdinaryLieMatrix n (z ⊗ₜ[ℝ] X) = z • (X : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal :=
  glRealComplexMatrix_tmul z X

/-- Restrict the ordinary matrix coordinate isomorphism to the center. -/
abbrev realOrdinaryMatrixCenter (n : ℕ) := center (enveloping (realOrdinaryLieMatrix n))

private theorem changeCoordinates (z : (glReal n).envelopingCenter) :
    center (enveloping (unitMatrixLieEquiv n)) (center (enveloping (glRealPairedLieProduct σ hσ)) z) =
      realOrdinaryMatrixCenter n z := by
  let a := (enveloping (unitMatrixLieEquiv n)).toAlgHom.comp
    (enveloping (glRealPairedLieProduct σ hσ)).toAlgHom
  let b := (envMap (conjLieB U)).comp (enveloping (realOrdinaryLieMatrix n)).toAlgHom
  have hab : a = b := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X
    simp only [a,b,LieHom.comp_apply,AlgHom.coe_toLieHom,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
      LieEnvelopingEquiv.enveloping_generator,envMap_ι]
    rfl
  apply Subtype.ext
  change a z.val = _
  rw [hab]
  exact inversePairing_fixes σ hσ U rfl _ (realOrdinaryMatrixCenter n z).property

/-- Computing the normalized character does not depend on the pairing. -/
def RealPairedCharacterCoordinatesStatement (lam : Fin n → ℂ) : Prop :=
  ∀ z : (glReal n).envelopingCenter, realPairedNormalizedCharacter σ hσ lam z =
    VermaShifted.character n (fun i => lam i + rho n i) (realOrdinaryMatrixCenter n z)

theorem realPairedCharacterCoordinates (lam : Fin n → ℂ) : RealPairedCharacterCoordinatesStatement σ hσ lam := by
  intro z
  rw [← changeCoordinates σ hσ z, ← singlePlaceDiagonalCharacter]
  simp only [realPairedNormalizedCharacter, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  apply congrArg (matrixLeviDiagonalCharacter (fun _ : Unit => n) (fun _ i => lam i + rho n i))
  apply Subtype.ext
  exact (enveloping (unitMatrixLieEquiv n)).symm_apply_apply _ |>.symm

theorem realPairedNormalizedCharacter_changePairing (τ : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)
    (lam : Fin n → ℂ) : realPairedNormalizedCharacter σ hσ lam = realPairedNormalizedCharacter τ hτ lam := by
  ext z
  exact (realPairedCharacterCoordinates σ hσ lam z).trans (realPairedCharacterCoordinates τ hτ lam z).symm

#check RealPairedCharacterCoordinatesStatement
end Langlands.RealReductive
