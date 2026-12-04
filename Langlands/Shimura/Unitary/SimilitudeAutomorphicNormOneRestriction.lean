import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacter
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # Restriction of an automorphic central character to the norm-one real slice -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "A∞" => KottwitzReal.positiveRealScalars
local notation "K∞" => D.archimedeanCentralizer C
local notation "G₁" => KottwitzReal.normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

/-- The absolute multiplier-one slice equals the multiplier-one subgroup in the Harris
rank range. -/
theorem normOne_eq_multiplierKer (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) :
    G₁ = ((σ).baseChange ℝ).multiplier.ker := by
  ext g
  change (multiplier σ g) ^ 2 = 1 ↔ multiplier σ g = 1
  refine ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
  apply Units.ext
  have hpos : 0 < (multiplier σ g : ℝ) := D.realMultiplier_positive C hr g
  have hsq := congrArg (fun x : ℝˣ => (x : ℝ)) h
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hsq
  have he : (((multiplier σ g) : ℝ) - 1) * (((multiplier σ g) : ℝ) + 1) = 0 := by
    nlinarith only [hsq]
  rcases mul_eq_zero.mp he with h₁ | h₂
  · exact sub_eq_zero.mp h₁
  · exact (ne_of_gt (add_pos hpos zero_lt_one) h₂).elim

/-- In the Harris rank range the normalization lies in the actual unitary group. -/
def normOneUnitaryEquiv (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished) :
    G₁ ≃* ((σ).baseChange ℝ).unitary :=
  (MulEquiv.subgroupCongr (D.normOne_eq_multiplierKer C hr)).trans
    ((σ).baseChange ℝ).unitaryEquivKernel.symm

/-- The positive real scalar points of the similitude group belong to its archimedean
stabilizer. -/
def positiveRealScalarStabilizer : A∞ →* K∞ :=
  ((scalarPoint σ).comp positiveRealScalars.subtype).codRestrict K∞ (fun r => by
    change scalarPoint σ r.1 ∈ K∞
    rw [D.mem_archimedeanCentralizer_iff C]
    intro z
    exact Algebra.commutes (r.1 : ℝ) (D.kottwitzRealHom C z))

/-- Positive real scalar points commute with the entire archimedean stabilizer. -/
theorem positiveRealScalarStabilizer_commute (a : A∞) (k : K∞) :
    Commute (D.positiveRealScalarStabilizer C a) k := by
  have h := (Subgroup.mem_center_iff.mp (scalarCentral σ a.1).2) k.1
  exact Subtype.ext h.symm

/-- Positive real scalar points have trivial adjoint action on the complexified Lie algebra. -/
theorem positiveRealScalarStabilizer_ad (a : A∞) (X : D.complexLieAlgebra) :
    (D.archimedeanPair C).ad (D.positiveRealScalarStabilizer C a) X = X := by
  have h (x : D.realLieAlgebra) : D.realAdjoint (scalarPoint σ a.1) x = x := by
    apply Subtype.ext
    change (algebraMap ℝ (ℝ ⊗[ℚ] A) (a.1 : ℝ)) * (x : ℝ ⊗[ℚ] A) *
      (↑((scalarUnits a.1 : (ℝ ⊗[ℚ] A)ˣ)⁻¹) : ℝ ⊗[ℚ] A) = (x : ℝ ⊗[ℚ] A)
    rw [Algebra.commutes (a.1 : ℝ) (x : ℝ ⊗[ℚ] A), mul_assoc]
    change (x : ℝ ⊗[ℚ] A) * (((scalarUnits a.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) *
      (↑((scalarUnits a.1 : (ℝ ⊗[ℚ] A)ˣ)⁻¹) : ℝ ⊗[ℚ] A)) = (x : ℝ ⊗[ℚ] A)
    rw [Units.mul_inv, mul_one]
  change D.complexAdjoint (scalarPoint σ a.1) X = X
  induction X using TensorProduct.inductionOn with
  | tmul c x => rw [D.complexAdjoint_tmul, h]
  | add X Y hX hY => rw [map_add, hX, hY]

variable (χ : A∞ →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ

/-- An automorphic form with positive real central character transforms by the character
on multiplying its real variable by a positive scalar. -/
theorem automorphicPositiveRealScalar_apply (φ : Forms) (r : A∞) (a : D.AdelicPoints) :
    φ.1.1 (a.1 * scalarPoint σ r.1, a.2) = (χ r : ℂ) * φ.1.1 a := by
  have h := congrArg (fun f : D.automorphicForms C => f.1 a) (φ.2 r)
  change (D.realTranslation (scalarPoint σ r.1) (D.automorphicToSmooth C φ.1)).1 a =
    (χ r : ℂ) * φ.1.1 a at h
  rw [realTranslation_apply_coe] at h
  exact h

/-- Restriction of the fixed-character forms to the real slice with multiplier of absolute
value one, retaining the finite-adelic variable. -/
def automorphicCharacterNormOneRestriction : Forms →ₗ[ℂ] (G₁ × Gf → ℂ) where
  toFun φ a := φ.1.1 (a.1.1, a.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A fixed-character automorphic form is recovered from the restriction by normalization
of its real variable. -/
theorem automorphicCharacterNormOneRestriction_reconstruct (φ : Forms) (g : (σ).Points ℝ) (k : Gf) :
    φ.1.1 (g, k) = (χ ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩ : ℂ) *
      D.automorphicCharacterNormOneRestriction C χ φ (normalized σ g, k) := by
  have h := D.automorphicPositiveRealScalar_apply C χ φ
    ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩ ((normalized σ g).val, k)
  change φ.1.1 ((normalized σ g).val * scalarPoint σ (scale σ g), k) =
    (χ ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩ : ℂ) *
      D.automorphicCharacterNormOneRestriction C χ φ (normalized σ g, k) at h
  have hComm := (Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ g)).2) (normalized σ g).val
  change (normalized σ g).val * scalarPoint σ (scale σ g) =
    scalarPoint σ (scale σ g) * (normalized σ g).val at hComm
  rwa [hComm, scalarPoint_mul_normalized] at h

theorem automorphicCharacterNormOneRestriction_injective :
    Function.Injective (D.automorphicCharacterNormOneRestriction C χ) := by
  intro φ ψ h
  apply Subtype.ext
  apply Subtype.ext
  funext a
  exact (D.automorphicCharacterNormOneRestriction_reconstruct C χ φ a.1 a.2).trans
    ((congrArg (fun f : G₁ × Gf → ℂ =>
        (χ ⟨scale σ a.1, scale_mem_positiveRealScalars σ a.1⟩ : ℂ) *
          f (normalized σ a.1, a.2)) h).trans
      (D.automorphicCharacterNormOneRestriction_reconstruct C χ ψ a.1 a.2).symm)

end Langlands.Shimura.CentralSimpleUnitaryData
