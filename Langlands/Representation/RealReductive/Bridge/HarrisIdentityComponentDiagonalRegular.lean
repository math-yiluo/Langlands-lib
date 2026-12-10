import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTorusGroup
import Langlands.Representation.RealReductive.CartanExponentialRegularity
import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular

/-! # Regular diagonal points of the multiplier-one Harris group -/

noncomputable section

open Algebra NumberField Module Polynomial
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open Langlands.HarmonicAnalysis.UnitConjugation
open RealReductiveGroup (adjointDifference weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference)

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A] [Fintype (E →+* ℝ)]

local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation:max "P" g:max => pointMatrices D C (g : Z).1.1

private theorem adjointDifference_natTrailingDegree (g : Z) :
    ((S°).adjointDifference g).charpoly.natTrailingDegree =
      (adjointEndomorphism ℂ (P g)).charpoly.natTrailingDegree := by
  let f := ((S°).adjoint g).toLinearMap
  let e := (harrisIdentityComponentComplexLieEquiv D C).toLinearEquiv
  have hconj : e.conj (f.baseChange ℂ) =
      LinearMap.mulLeft ℂ (P g) ∘ₗ LinearMap.mulRight ℂ (P (g⁻¹)) := by
    refine LinearMap.ext fun Y => ?_
    rw [LinearEquiv.conj_apply_apply]
    change e ((S°).complexAdjoint g (e.symm Y)) = P g * (Y * P (g⁻¹))
    have h := harrisIdentityComponent_complexAdjoint_matrices D C g (e.symm Y)
    change e ((S°).complexAdjoint g (e.symm Y)) = P g * e (e.symm Y) * P (g⁻¹) at h
    rwa [LinearEquiv.apply_symm_apply, mul_assoc] at h
  have hg (x : Z) : P x * P (x⁻¹) = 1 := by
    funext τ
    exact pointMatrices_mul_inv D C x.1.1 τ
  have hshift : f.charpoly.rootMultiplicity 1 =
      ((S°).adjointDifference g).charpoly.natTrailingDegree := by
    change f.charpoly.rootMultiplicity 1 = (f - 1).charpoly.natTrailingDegree
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
    rw [← one_smul ℝ (1 : Module.End ℝ (S°).lieAlgebra), LinearMap.charpoly_sub_smul]
  rw [← hshift, eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, map_one,
    ← LinearMap.charpoly_baseChange, ← LinearEquiv.charpoly_conj e, hconj,
    ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_conj_one_eq (hg g) (by simpa only [inv_inv] using hg g⁻¹),
    LinearMap.finrank_maxGenEigenspace_zero_eq]

/-- Diagonal points with distinct entries in each matrix block have nonzero Weyl discriminant. -/
theorem harrisIdentityComponent_isRegular_of_diagonal (g : Z) (d : I → Fin n → ℂ)
    (hd : ∀ τ, Function.Injective (d τ)) (hg : ∀ τ, P g τ = Matrix.diagonal (d τ)) :
    (S°).IsRegular g := by
  let r := ∑ _τ : I, n
  have hmin (x : Z) : r ≤ ((S°).adjointDifference x).charpoly.natTrailingDegree := by
    change (∑ _τ : I, n) ≤ _
    rw [adjointDifference_natTrailingDegree D C,
      ← (regularMatrixProduct ℂ M I (fun _ => n) AlgEquiv.refl).1]
    exact lieAlgebraRank_le ℂ _
  have hg' : ((S°).adjointDifference g).charpoly.natTrailingDegree = r := by
    rw [adjointDifference_natTrailingDegree D C, adjointZeroMultiplicity_pi]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hg τ]
    simpa only [Fintype.card_fin] using (diagonalAdjoint ℂ (Fin n) (d τ) (hd τ)).1
  have hne : ((S°).adjointDifference g).charpoly.coeff r ≠ 0 := by
    rw [← hg']
    exact mt trailingCoeff_eq_zero.mp ((S°).adjointDifference g).charpoly_monic.ne_zero
  unfold RealReductiveGroup.IsRegular RealReductiveGroup.weylDiscriminant
  rw [weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  convert hne using 2
  apply (Nat.find_eq_iff _).mpr
  constructor
  · let := connectedSpace_harrisIdentityComponent_zeroGroup D C
    refine ⟨g, isPreconnected_univ.subset_connectedComponent (Set.mem_univ _) (Set.mem_univ g), ?_⟩
    rwa [weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
  · rintro j hj ⟨x, _, hx⟩
    rw [weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference] at hx
    exact hx (coeff_eq_zero_of_lt_natTrailingDegree (hj.trans_le (hmin x)))

end Langlands.RealReductive.Bridge
