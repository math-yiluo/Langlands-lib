import Langlands.Representation.RealReductive.Bridge.HarrisNormOnePairStatement
import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeProof
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeGroupProof
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentTransfer

/-! # Comparison of the two norm-one pairs -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C
local notation "I" => (E →+* ℝ)
local notation "K₀" => harrisCompactFactor D C
local notation "Kc" => harrisUnitaryCompact n I C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n I C.distinguished
local notation "ι" => harrisNormOnePairInclusion D C
local notation "rankAlternative" => (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)

variable [Module.Finite ℚ A]

private theorem zeroGroup_eq_multiplierKer (hr : rankAlternative) :
    (R).zeroGroup = (multiplier σ).ker := by
  change (similitudeReal σ (D.realPositiveKottwitzHom C)).zeroGroup = _
  rw [zeroGroup_eq_normOne σ (D.realPositiveKottwitzHom C),
    normOne_eq_multiplier_ker_of_rank D C hr]

private theorem mem_normOneMaximalCompact_iff (g : (R).zeroGroup) :
    g ∈ (S).maximalCompact ↔ g.val ∈ (R).maximalCompact := by
  change g ∈ ((R).zeroReductive (isInnerType_harrisSimilitude D C)).maximalCompact ↔ _
  rw [RealReductiveGroup.zeroReductive_maximalCompact, Subgroup.mem_subgroupOf]

private def compactFactorToNormOne (hr : rankAlternative) (k : K₀) :
    (S).maximalCompact := by
  have hker : k.val ∈ (multiplier σ).ker := k.prop.2
  have hz : k.val ∈ (R).zeroGroup := by
    rw [zeroGroup_eq_multiplierKer D C hr]
    exact hker
  refine ⟨⟨k.val, hz⟩, (mem_normOneMaximalCompact_iff D C ⟨k.val, hz⟩).mpr ?_⟩
  rw [RealReductiveGroup.mem_maximalCompact]
  exact harrisSimilitude_cartan_eq_of_mem_harrisCompactFactor D C k.prop

private def compactFactorOfNormOne (hr : rankAlternative) (k : (S).maximalCompact) :
    K₀ := by
  have hk : k.val.val ∈ (R).maximalCompact :=
    (mem_normOneMaximalCompact_iff D C k.val).mp k.prop
  have hker : k.val.val ∈ (multiplier σ).ker := by
    rw [← zeroGroup_eq_multiplierKer D C hr]
    exact k.val.prop
  have hstab : k.val.val ∈ D.archimedeanCentralizer C :=
    (mem_harrisStabilizer_iff_multiplier_eq_one D C hk).mpr hker
  exact ⟨k.val.val, hstab, hker⟩

private def compactFactorEquiv (hr : rankAlternative) : K₀ ≃* (S).maximalCompact where
  toFun := compactFactorToNormOne D C hr
  invFun := compactFactorOfNormOne D C hr
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

omit [Module.Finite ℚ A] in
/-- The matrix comparison preserves the pair and the inclusion into the
similitude group. -/
theorem harrisNormOnePair : HarrisNormOnePairStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro hr e heTmul heAd heK heZero
  let eK := ((D.harrisNormOneCompactChart C).trans (compactFactorEquiv D C hr)).symm
  let eL : (S).complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n I := {
    toFun X := HarrisUnitaryLieAlgebra.mk (e X)
    invFun Y := e.symm Y.matrices
    left_inv := e.symm_apply_apply
    right_inv Y := HarrisUnitaryLieAlgebra.ext (e.apply_symm_apply Y.matrices)
    map_add' X Y := HarrisUnitaryLieAlgebra.ext (map_add e X Y)
    map_smul' c X := HarrisUnitaryLieAlgebra.ext (map_smul e c X)
    map_lie' {X Y} := HarrisUnitaryLieAlgebra.ext (e.map_lie X Y) }
  have hk (k : (S).maximalCompact) : ((ι).groupHom (eK k)).val = k.val.val :=
    congrArg (fun x : (S).maximalCompact => x.val.val) (eK.symm_apply_apply k)
  have hMat (k : (S).maximalCompact) :
      (eK k).val.val.val = pointMatrices D C k.val.val := by
    rw [← hk k, ← D.harrisNormOneGroupChart_symm_compact C]
    change _ = (D.realMatrixEquiv C) ((D.realMatrixEquiv C).symm _)
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨eK, eL, hk, fun _ => rfl, heK, ?_, ?_, ?_⟩
  · intro k X
    apply HarrisUnitaryLieAlgebra.ext
    change e ((S).complexAdjoint k.val X) =
      (eK k).val.val.val * e X * ((eK k).val.val⁻¹).val
    rw [heAd, hMat]
    have hi := hMat k⁻¹
    rw [map_inv] at hi
    exact congrArg (fun U => pointMatrices D C k.val.val * e X * U) hi.symm
  · intro X
    let Y := harrisNormOneRealDirection D C X
    apply (D.complexLieChartEquiv C).injective
    change D.complexLieChartEquiv C ((D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I (eL ((1 : ℂ) ⊗ₜ[ℝ] X)))) =
        D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] Y)
    rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_tmul C, one_smul]
    apply HarrisLieAlgebra.ext
    · have hY := (harrisSimilitudeRealLieEquiv D C).apply_symm_apply
        ((R).zeroLieInclusion (isInnerType_harrisSimilitude D C) X)
      have hν := congrArg (fun Z : (R).lieAlgebra =>
        SimilitudeAmbient.snd (Z : SimilitudeAmbient A)) hY
      change ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y =
        SimilitudeAmbient.snd (X : SimilitudeAmbient A) at hν
      change (0 : ℂ) = (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y : ℂ)
      rw [hν, heZero X, Complex.ofReal_zero]
    · change e ((1 : ℂ) ⊗ₜ[ℝ] X) = D.realMatrixEquiv C (Y : ℝ ⊗[ℚ] A)
      rw [heTmul, one_smul]
      rfl
  · intro X
    let Z := (R).zeroLieInclusion (isInnerType_harrisSimilitude D C) X
    have hdir : harrisSimilitudeRealLieEquiv D C (harrisNormOneRealDirection D C X) = Z :=
      (harrisSimilitudeRealLieEquiv D C).apply_symm_apply Z
    calc
      _ = (R).exp Z := (R).coe_exp_zeroReductive (isInnerType_harrisSimilitude D C) X
      _ = _ := by rw [← harrisSimilitude_exp_eq_pointsExp, hdir]

end Langlands.RealReductive.Bridge
