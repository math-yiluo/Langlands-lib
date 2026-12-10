import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData
import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The matrix Lie algebra of the multiplier-one Harris group -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient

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

local notation "σ" => D.rationalInvolution
local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "Z" => (R°).zeroGroup
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "mat" => harrisAmbientMatrices D C
local notation "σM" => harrisArchimedeanInvolution n I C.distinguished
local notation "J" τ:max => signatureMatrix n (if τ = C.distinguished then n - 1 else n)

variable [Module.Finite ℚ A]

/-- The multiplier coordinate of an exponential is the real exponential of that coordinate. -/
private theorem snd_exp (X : B) :
    letI := moduleNormedRing B
    snd (NormedSpace.exp X) = Real.exp (snd X) := by
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  have : IsModuleTopology ℝ (ℝ ⊗[ℚ] A) := ⟨rfl⟩
  rw [Real.exp_eq_exp_ℝ]
  apply NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (snd (A := A)) continuous_snd X
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

/-- The Lie algebra of the multiplier-one group is the zero multiplier direction in the
similitude Lie algebra. -/
theorem mem_harrisIdentityComponent_lieAlgebra_iff {X : B} :
    X ∈ 𝔤 ↔ X ∈ (harrisSimilitude D C).lieAlgebra ∧ snd X = 0 := by
  let := moduleNormedRing B
  rw [← (harrisSimilitude D C).identityComponent_lieAlgebra]
  constructor
  · intro hX
    have he := (S°).mem_lieAlgebra.mp hX
    refine ⟨(R°).mem_lieAlgebra.mpr (fun t => ?_), ?_⟩
    · obtain ⟨g, hg⟩ := he t
      exact ⟨g.val, hg⟩
    · obtain ⟨g, hg⟩ := he 1
      rw [one_smul] at hg
      have hm := multiplier_eq_one_of_mem_identityComponent_zeroGroup σ
        (D.realPositiveKottwitzHom C) g.2
      have hs := congrArg (snd (A := A)) hg
      change ((multiplier σ g.1.1 : ℝˣ) : ℝ) = _ at hs
      rw [hm, Units.val_one, snd_exp] at hs
      apply Real.exp_injective
      rw [Real.exp_zero]
      exact hs.symm
  · rintro ⟨hX, hz⟩
    apply (S°).mem_lieAlgebra.mpr
    intro t
    let g := (R°).exp (t • ⟨X, hX⟩)
    have he : (((R°).toUnits g : Bˣ) : B) = NormedSpace.exp (t • X) :=
      (R°).coe_toUnits_exp _
    have hs := congrArg (snd (A := A)) he
    change ((multiplier σ g.1 : ℝˣ) : ℝ) = _ at hs
    rw [snd_exp, map_smul, hz, smul_zero, Real.exp_zero] at hs
    have hg : g ∈ (R°).zeroGroup :=
      (mem_identityComponent_zeroGroup_iff σ (D.realPositiveKottwitzHom C)).mpr (Units.ext hs)
    exact ⟨⟨g, hg⟩, he⟩

/-- Membership in the multiplier-one Lie algebra in matrix coordinates. -/
theorem mem_harrisLie_matrices_iff {X : B} :
    X ∈ 𝔤 ↔ snd X = 0 ∧ σM (mat X) = -mat X := by
  rw [mem_harrisIdentityComponent_lieAlgebra_iff D C]
  change ((X ∈ (similitudeReal σ (D.realPositiveKottwitzHom C)).lieAlgebra) ∧ snd X = 0) ↔ _
  rw [mem_similitudeReal_lieAlgebra_iff]
  refine ⟨fun ⟨h, hz⟩ => ⟨hz, ?_⟩, fun ⟨hz, h⟩ => ⟨?_, hz⟩⟩
  · rw [hz, map_zero] at h
    apply eq_neg_of_add_eq_zero_right
    have he := congrArg (D.realMatrixEquiv C) h
    simpa only [map_add, map_zero, harrisAmbientMatrices, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, CentralSimpleUnitaryData.realMatrixEquiv,
      C.realMatrixEquiv_involution] using he
  · rw [hz, map_zero]
    apply (D.realMatrixEquiv C).injective
    rw [map_add, map_zero]
    change mat X + C.realMatrixEquiv D.totallyRealBasis
      (D.toSecondKindInvolution.rationalInvolution.baseChange ℝ (fst X)) = 0
    rw [C.realMatrixEquiv_involution D.totallyRealBasis]
    change mat X + σM (mat X) = 0
    rw [h, add_neg_cancel]

omit [Module.Finite ℚ A] in
/-- The algebra embedding on the multiplier-one group has second coordinate one. -/
theorem harrisIdentityComponent_toUnits_snd (g : Z) : snd ((S°).toUnits g : B) = 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  change ((multiplier σ g.1.1 : ℝˣ) : ℝ) = 1
  rw [multiplier_eq_one_of_mem_identityComponent_zeroGroup σ (D.realPositiveKottwitzHom C) g.2]
  rfl

omit [Module.Finite ℚ A] in
/-- The first coordinate of the algebra embedding is the Harris matrix tuple. -/
theorem harrisIdentityComponent_toUnits_matrices (g : Z) :
    mat ((S°).toUnits g : B) = pointMatrices D C g.1.1 :=
  rfl

omit [Module.Finite ℚ A] in
/-- The chart is injective on the multiplier-one group. -/
theorem harrisIdentityComponent_pointMatrices_injective :
    Function.Injective (fun g : Z => pointMatrices D C g.1.1) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro g h he
  apply (S°).toUnits_injective
  apply Units.ext
  apply SimilitudeAmbient.ext
  · exact (D.realMatrixEquiv C).injective he
  · rw [harrisIdentityComponent_toUnits_snd D C, harrisIdentityComponent_toUnits_snd D C]

/-- The matrix chart is injective on the multiplier-one Lie algebra. -/
theorem harrisIdentityComponent_lieMatrices_injective :
    Function.Injective (fun X : 𝔤 => mat (X : B)) := by
  intro X Y h
  apply Subtype.ext
  apply SimilitudeAmbient.ext
  · exact (D.realMatrixEquiv C).injective h
  · rw [((mem_harrisLie_matrices_iff D C).mp X.2).1,
      ((mem_harrisLie_matrices_iff D C).mp Y.2).1]

omit [Module.Finite ℚ A] in
/-- The ambient algebra adjoint has conjugate transpose as its matrix part. -/
theorem harrisIdentityComponent_dagger_matrices (X : B) :
    mat ((S°).dagger X) = star (mat X) := by
  change (D.realMatrixEquiv C) ((D.realPositiveKottwitzHom C).val.twist (fst X)) = _
  rw [D.realPositiveKottwitzHom_val, AlgebraInvolution.ComplexHom.twist_conj]
  exact C.realComplexHom_twist_matrix D.totallyRealBasis (fst X)

omit [Module.Finite ℚ A] in
/-- The ambient algebra adjoint preserves the second coordinate. -/
theorem harrisIdentityComponent_dagger_snd (X : B) : snd ((S°).dagger X) = snd X := rfl

/-- Real matrix coordinates identify the Lie algebra with the skew form for the Harris
signature adjoint. -/
def harrisIdentityComponentRealLieEquiv : 𝔤 ≃ₗ[ℝ] normOneMatrixLie D C :=
  LinearEquiv.ofBijective
    (((mat).toLinearMap.comp (𝔤).toSubmodule.subtype).codRestrict (normOneMatrixLie D C)
      (fun X => (mem_normOneMatrixLie_iff D C).mpr ((mem_harrisLie_matrices_iff D C).mp X.2).2))
    ⟨fun _ _ h => harrisIdentityComponent_lieMatrices_injective D C (congrArg Subtype.val h),
      fun Y => by
        let X : B := ((D.realMatrixEquiv C).symm Y, 0)
        have hX : mat X = (Y : M) := (D.realMatrixEquiv C).apply_symm_apply Y
        refine ⟨⟨X, (mem_harrisLie_matrices_iff D C).mpr ⟨rfl, ?_⟩⟩, Subtype.ext hX⟩
        rw [hX]
        exact (mem_normOneMatrixLie_iff D C).mp Y.2⟩

/-- The underlying matrices of the real Lie equivalence. -/
theorem harrisIdentityComponentRealLieEquiv_apply (X : 𝔤) :
    (harrisIdentityComponentRealLieEquiv D C X : M) = mat (X : B) := rfl

omit [Module.Finite ℚ A] in
/-- The Lie bracket maps to the blockwise matrix commutator. -/
theorem harrisIdentityComponent_lieMatrices_lie (X Y : 𝔤) :
    mat (⁅X, Y⁆ : 𝔤) = ⁅mat (X : B), mat (Y : B)⁆ := by
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, map_sub,
    map_mul, map_mul, LieRing.of_associative_ring_bracket]

/-- The complex extension of the real matrix chart. -/
private def harrisIdentityComponentComplexLinearEquiv : (S°).complexLieAlgebra ≃ₗ[ℂ] M :=
  ((harrisIdentityComponentRealLieEquiv D C).baseChange ℝ ℂ _ _).trans
    (normOneMatrixComplexification D C)

/-- The complexified Lie algebra in matrix coordinates. -/
def harrisIdentityComponentComplexLieEquiv : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ M where
  __ := harrisIdentityComponentComplexLinearEquiv D C
  map_lie' := by
    let f := harrisIdentityComponentComplexLinearEquiv D C
    have htmul (z : ℂ) (X : 𝔤) : f (z ⊗ₜ[ℝ] X) = z • mat (X : B) := by
      simp only [f, harrisIdentityComponentComplexLinearEquiv, LinearEquiv.trans_apply,
        LinearEquiv.baseChange_tmul, normOneMatrixComplexification_tmul,
        harrisIdentityComponentRealLieEquiv_apply]
    intro X Y
    change f ⁅X, Y⁆ = ⁅f X, f Y⁆
    induction X using TensorProduct.inductionOn with
    | add X X' hX hX' => simp only [add_lie, map_add, hX, hX']
    | tmul z X =>
      induction Y using TensorProduct.inductionOn with
      | add Y Y' hY hY' =>
        rw [lie_add (z ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] 𝔤) Y Y', map_add, hY, hY', map_add, lie_add]
      | tmul t Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, htmul, htmul, htmul,
          smul_lie, lie_smul, smul_smul, harrisIdentityComponent_lieMatrices_lie D C]

/-- Pure tensors map to the scalar multiple of their real matrix tuple. -/
@[simp] theorem harrisIdentityComponentComplexLieEquiv_tmul (z : ℂ) (X : 𝔤) :
    harrisIdentityComponentComplexLieEquiv D C (z ⊗ₜ[ℝ] X) = z • mat (X : B) := by
  change harrisIdentityComponentComplexLinearEquiv D C (z ⊗ₜ[ℝ] X) = _
  rw [harrisIdentityComponentComplexLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, normOneMatrixComplexification_tmul,
    harrisIdentityComponentRealLieEquiv_apply]

omit [Module.Finite ℚ A] in
/-- The real adjoint action is blockwise matrix conjugation. -/
theorem harrisIdentityComponent_adjoint_matrices (g : Z) (X : 𝔤) :
    mat (((S°).adjoint g X : 𝔤) : B) =
      pointMatrices D C g.1.1 * mat (X : B) * pointMatrices D C (g⁻¹).1.1 := by
  let : Module.Finite ℚ A := D.finite_rat
  change mat (((S°).toUnits g : B) * (X : B) * ((S°).toUnits g⁻¹ : B)) = _
  rw [map_mul, map_mul, harrisIdentityComponent_toUnits_matrices, harrisIdentityComponent_toUnits_matrices]

/-- On the complexified Lie algebra the adjoint action remains blockwise conjugation. -/
theorem harrisIdentityComponent_complexAdjoint_matrices (g : Z) (Y : (S°).complexLieAlgebra) :
    harrisIdentityComponentComplexLieEquiv D C ((S°).complexAdjoint g Y) =
      pointMatrices D C g.1.1 * harrisIdentityComponentComplexLieEquiv D C Y *
        pointMatrices D C (g⁻¹).1.1 := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    rw [RealReductiveGroup.complexAdjoint_tmul, harrisIdentityComponentComplexLieEquiv_tmul,
      harrisIdentityComponentComplexLieEquiv_tmul, harrisIdentityComponent_adjoint_matrices,
      mul_smul_comm, smul_mul_assoc]
  | add X Y hX hY => simp only [map_add, hX, hY, mul_add, add_mul]

end Langlands.RealReductive.Bridge
