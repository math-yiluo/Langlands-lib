import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative

/-! # Cancellation of the scalar actions on Harris relative coefficients -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura.LevelHecke

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The tensor product of the Lie action on fixed vectors of a commuting finite action
with a second Lie representation. This is the Lie action on the coefficients of the
level relative cohomology. -/
abbrev levelTensorLieRepresentation {G L M W : Type*} [Group G] [LieRing L]
    [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {σG : Representation ℂ G M} (U : Subgroup G) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (hL : ∀ g x, σG g * σL x = σL x * σG g) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ W) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (fixedVectors σG U ⊗[ℂ] W) :=
  lieTensorRepresentation (fixedLevelLieAction U σL hL) ξL

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ)
  (U : Subgroup D.rationalInvolution.FiniteAdelicPoints)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "ρA" => D.automorphicCharacterLevelKAction C z χ hz U
local notation "ρW" => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "πA" => D.automorphicCharacterLevelLieAction C z χ had U
local notation "πW" => D.coefficientCharacterLieAction C z χ⁻¹ had ρ

/-- Inverse central characters give trivial positive scalar action on the
tensor product of the fixed-level forms and coefficient vectors. -/
theorem automorphicLevelTensor_positiveRealScalar (r : positiveRealScalars) :
    ((ρA).tprod ρW) (z r) = 1 := by
  apply TensorProduct.ext'
  intro f w
  simp only [Representation.tprod_apply, TensorProduct.map_tmul, Module.End.one_apply]
  have hf : ρA (z r) f = (χ r : ℂ) • f := Subtype.ext (Subtype.ext (f.val.property r))
  have hw : ρW (z r) w = ((χ r : ℂ)⁻¹) • w := by
    apply Subtype.ext
    have h := w.property r
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at h
    rw [Submodule.coe_smul]
    exact h
  rw [hf, hw, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    mul_inv_cancel₀ (Units.ne_zero (χ r)), one_smul]

variable [Module.Finite ℚ A]

private theorem coefficientLie_positiveRealScalar_eq_neg_smul {c : ℂ}
    (hc : HasDerivAt (fun t => (χ (positiveRealScalarExp t) : ℂ)) c 0) (v : Wχ) :
    D.coefficientLie ρ Z v.val = (-c) • v.val := by
  have hz' : D.coefficientLie ρ Z v.val + c • v.val = 0 := by
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
    have hd := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ
      D.positiveRealScalarLieGenerator ℓ v.val
    have hcurve (t : ℝ) :
        (χ (positiveRealScalarExp t) : ℂ) *
          ℓ (D.coefficientRepresentation ρ (D.pointsExp C (t • D.positiveRealScalarLieGenerator))
            v.val) = ℓ v.val := by
      have h := v.property (positiveRealScalarExp t)
      change D.coefficientRepresentation ρ
          (scalarPoint D.rationalInvolution (positiveRealScalarExp t).val) v.val =
        ((χ⁻¹) (positiveRealScalarExp t) : ℂ) • v.val at h
      rw [D.pointsExp_positiveRealScalarLieGenerator C, h, map_smul, smul_eq_mul,
        MonoidHom.inv_apply, Units.val_inv_eq_inv_val, ← mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero _), one_mul]
    have hprod := hc.mul hd
    simp only [zero_smul, pointsExp_zero, _root_.map_one, Module.End.one_apply,
      positiveRealScalarExp_zero, Units.val_one, one_mul] at hprod
    have hsum : c * ℓ v.val + ℓ (D.coefficientLie ρ Z v.val) = 0 :=
      (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hcurve t).symm)).unique
        (hasDerivAt_const (0 : ℝ) (ℓ v.val))
    exact hℓ (by rw [map_add, map_smul, smul_eq_mul, add_comm, hsum])
  simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz'

set_option maxHeartbeats 1200000 in
/-- The derivative of the positive scalar vanishes on the tensor product of
the fixed-level forms and the coefficient space of inverse character. -/
theorem automorphicLevelTensor_positiveRealScalarLie :
    levelTensorLieRepresentation (M := Aχ) (L := D.complexLieAlgebra)
      (σG := D.automorphicCharacterFiniteAction C z χ) U (D.automorphicCharacterLieAction C z χ had)
      (automorphicCharacterFiniteAction_commute_lie D C z χ had) πW Z = 0 := by
  apply TensorProduct.ext'
  intro f v
  simp only [lieTensorRepresentation_tmul, LinearMap.zero_apply]
  by_cases hf : f = 0
  · simp [hf]
  have hf' : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨c, hc⟩ := D.exists_hasDerivAt_automorphicCentralCharacter C χ f.val hf'
  have hA : πA Z f = c • f := by
    apply Subtype.ext
    apply Subtype.ext
    exact D.automorphicLie_positiveRealScalar_eq_smul C χ hc f.val
  have hW : πW Z v = (-c) • v := Subtype.ext
    (coefficientLie_positiveRealScalar_eq_neg_smul D C ρ χ hc v)
  rw [hA, hW, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  exact (add_smul c (-c) (f ⊗ₜ[ℂ] v)).symm.trans (by rw [add_neg_cancel, zero_smul])

end Langlands.Shimura.CentralSimpleUnitaryData
