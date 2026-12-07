import Langlands.Geometry.Manifold.LinearAdjointDifferential
import Langlands.Shimura.PEL.HarrisNormOneTemperedManifold
import Langlands.Shimura.PEL.HarrisNormOneTemperedPair

/-! # The tangent of the norm-one group in matrix coordinates -/

noncomputable section

open NumberField Algebra Set NormedSpace
open Langlands.LinearLieGroup Langlands.Geometry.Manifold
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "e" => normOneMatrixEquiv D C
local notation "h𝔧" => normOneMatrixExp D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

/-- The monoid homomorphism given by the matrices of a norm-one point. -/
def normOneMatrixRealization : G₁ →* M :=
  (Units.coeHom M).comp (normOneMatrixUnit D C)

/-- Matrix entries are smooth in the exponential charts. -/
theorem contMDiff_normOneMatrixRealization :
    letI := normOneChartedSpace D C
    ContMDiff I₁ 𝓘(ℝ, M) ∞ (normOneMatrixRealization D C) := by
  let := normOneChartedSpace D C
  intro g
  rw [contMDiffAt_iff_source]
  have hcoord : (normOneMatrixRealization D C : G₁ → M) ∘ (extChartAt I₁ g).symm =
      fun X : 𝔧 => normOneMatrixRealization D C g * exp (X : M) := by
    funext X
    change (((e ((e).symm (e g * (h𝔧).expG X))) : Mˣ) : M) = _
    rw [ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mul, Units.val_mul,
      IsExpLieAlgebra.coe_expG]
    rfl
  rw [hcoord]
  exact (contDiff_const.mul ((contDiff_exp M).comp (𝔧).subtypeL.contDiff)).contMDiff.contMDiffAt
    |>.contMDiffWithinAt

private theorem normOneChart_one_apply_one : normOneChart D C (1 : G₁) 1 = 0 := by
  change (h𝔧).chart (e 1) (e 1) = 0
  rw [map_one]
  have htarget : (0 : 𝔧) ∈ ((h𝔧).chart 1).target := by
    change (0 : M) ∈ (h𝔧).nhd
    exact (h𝔧).zero_mem_nhd
  have hr := ((h𝔧).chart 1).right_inv htarget
  change (h𝔧).chart 1 (1 * (h𝔧).expG 0) = 0 at hr
  simpa only [IsExpLieAlgebra.expG_zero, one_mul] using hr

/-- The differential of the matrix realization at the identity is the inclusion of the model. -/
theorem tangent_normOneMatrixRealization :
    letI := normOneChartedSpace D C
    LinearAdjoint.tangent (E := ↥𝔧) (normOneMatrixRealization D C) = (𝔧).subtypeL := by
  let := normOneChartedSpace D C
  have hf : ContMDiff I₁ 𝓘(ℝ, M) ∞ (normOneMatrixRealization D C) :=
    contMDiff_normOneMatrixRealization D C
  have hcoord :
      writtenInExtChartAt I₁ 𝓘(ℝ, M) (1 : G₁) (normOneMatrixRealization D C) =
        fun X : 𝔧 => exp (X : M) := by
    funext X
    change normOneMatrixRealization D C ((e).symm (e 1 * (h𝔧).expG X)) = exp (X : M)
    rw [map_one, one_mul]
    change (((e ((e).symm ((h𝔧).expG X))) : Mˣ) : M) = _
    rw [ContinuousMulEquiv.apply_symm_apply, IsExpLieAlgebra.coe_expG]
  have hbase : extChartAt I₁ (1 : G₁) 1 = 0 := normOneChart_one_apply_one D C
  have he := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)).comp (0 : 𝔧) (𝔧).subtypeL.hasFDerivAt
  have hd : HasMFDerivAt I₁ 𝓘(ℝ, M) (normOneMatrixRealization D C) (1 : G₁) (𝔧).subtypeL := by
    refine ⟨hf.continuous.continuousAt, ?_⟩
    rw [hcoord, hbase]
    have hcast :
        ((tangentSpaceCastModel 𝓘(ℝ, M) (normOneMatrixRealization D C 1)).toContinuousLinearMap ∘L
          (𝔧).subtypeL ∘L
            (tangentSpaceCastModel I₁ (1 : G₁)).symm.toContinuousLinearMap) = (𝔧).subtypeL :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hcast]
    simpa only [Function.comp_def, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      Submodule.subtypeL_apply] using he.hasFDerivWithinAt (s := range I₁)
  rw [LinearAdjoint.tangent, mvfderiv, hd.mfderiv]
  rfl

local notation "τ" => harrisArchimedeanInvolution n I C.distinguished
local notation "ν" => (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real)

/-- The real matrix model consists of the matrices skew for the signature adjoint. -/
theorem mem_normOneMatrixLie_iff {X : M} : X ∈ 𝔧 ↔ τ X = -X := by
  constructor
  · intro hX
    let c (t : ℝ) : G₁ := (e).symm ((h𝔧).expG (t • (⟨X, hX⟩ : 𝔧)))
    have hc : Continuous c :=
      (e).symm.continuous.comp ((h𝔧).continuous_expG.comp (continuous_id.smul continuous_const))
    have hc₀ : c 0 = 1 := by
      change (e).symm ((h𝔧).expG ((0 : ℝ) • (⟨X, hX⟩ : 𝔧))) = 1
      rw [zero_smul, IsExpLieAlgebra.expG_zero, map_one]
    have hm (t : ℝ) : multiplier σ (c t).val = 1 := by
      have hmem : c t ∈ connectedComponent (1 : G₁) :=
        (isPreconnected_range hc).subset_connectedComponent ⟨0, hc₀⟩ ⟨t, rfl⟩
      rw [connectedComponent_normOne D C] at hmem
      simpa only [mem_ofPred_eq, Subgroup.coe_one, map_one] using hmem
    let r := normOneMatrixRealization D C
    have hprod (t : ℝ) : r (c t) * τ (r (c t)) = 1 := by
      let g := realGroupChart D C (c t).val
      have hν : g.val.2 = 1 :=
        (C.realSimilitudesEquiv_multiplier D.totallyRealBasis (c t).val).trans (hm t)
      have h := ((τ).mem_similitudes_iff g.val).mp g.property
      rw [hν, Units.val_one, map_one] at h
      exact h
    have hval (t : ℝ) : r (c t) = exp (t • X) := by
      change (((e ((e).symm ((h𝔧).expG (t • (⟨X, hX⟩ : 𝔧))))) : Mˣ) : M) =
        exp (t • X)
      rw [ContinuousMulEquiv.apply_symm_apply, IsExpLieAlgebra.coe_expG]
      rfl
    have hderiv : HasDerivAt (fun t : ℝ => r (c t)) X 0 := by
      simpa only [hval, zero_smul, exp_zero, one_mul] using
        hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have hAdj := (τ).linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hderiv
    have hd := hderiv.mul hAdj
    change HasDerivAt (fun t => r (c t) * τ (r (c t)))
      (X * τ (r (c 0)) + r (c 0) * τ X) 0 at hd
    have hconst : (fun t => r (c t) * τ (r (c t))) = fun _ => 1 := funext hprod
    rw [hconst, hc₀, map_one r, (τ).apply_one, mul_one, one_mul] at hd
    exact eq_neg_of_add_eq_zero_right (hd.unique (hasDerivAt_const 0 (1 : M)))
  · intro hX
    let Y : B := (D.realMatrixEquiv C).symm X
    have hY : Y + ((σ).baseChange ℝ) Y = algebraMap ℝ B 0 := by
      apply (D.realMatrixEquiv C).injective
      rw [map_add, D.realMatrixEquiv_involution C, map_zero, map_zero]
      change D.realMatrixEquiv C ((D.realMatrixEquiv C).symm X) +
        τ (D.realMatrixEquiv C ((D.realMatrixEquiv C).symm X)) = 0
      rw [AlgEquiv.apply_symm_apply, hX, add_neg_cancel]
    let Y' : D.realLieAlgebra := ⟨Y, 0, hY⟩
    let Z : LinearMap.ker ν := ⟨Y', LinearMap.mem_ker.mpr
      (((σ).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real Y' hY)⟩
    apply (mem_lieSubmodule (isClosedEmbedding_normOneMatrixUnit D C).isClosed_range).mpr
    intro t
    refine ⟨normOnePointsExp D C (t • Z), Units.ext ?_⟩
    change D.realMatrixEquiv C (D.realExp C (t • Y)) = exp (t • X)
    rw [D.realMatrixEquiv_realExp C, map_smul, show D.realMatrixEquiv C Y = X from
      (D.realMatrixEquiv C).apply_symm_apply X]

end Langlands.Shimura.KottwitzReal
