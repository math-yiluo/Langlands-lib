import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent

/-!
# Differential of exponential charts

An ambient differentiable curve through the identity has the same initial
velocity in the exponential chart of a linear real reductive group. This
identifies tangent conjugation with ambient conjugation and identifies the
tangent Lie bracket with the ambient commutator.
-/

noncomputable section

open Function NormedSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup Langlands.Geometry.Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "valG" => fun g : G => ((R.toUnits g : 𝔸ˣ) : 𝔸)

/-- In the identity exponential chart, a curve with initial ambient
velocity `X` has chart derivative `X`. -/
theorem hasDerivAt_expChart_one {γ : ℝ → G} {X : R.lieAlgebra}
    (h₀ : γ 0 = 1) (hγ : HasDerivAt (valG ∘ γ) (X : 𝔸) 0) :
    HasDerivAt (R.expChart 1 ∘ γ) X 0 := by
  have hval : (valG ∘ γ) 0 = 1 := by simp [h₀]
  have hlog := hasFDerivAt_expSymm_one (𝔸 := 𝔸)
  rw [← hval] at hlog
  have h := hlog.comp_hasDerivAt 0 hγ
  let p := subspaceProj R.lieAlgebra.toSubmodule
  have heq (g : G) : R.expChart 1 g = p ((expPartialHomeomorph 𝔸).symm (valG g)) := by
    change p ((expPartialHomeomorph 𝔸).symm (((((R.toUnits.rangeRestrict 1)⁻¹ *
      R.toUnits.rangeRestrict g : R.toUnits.range) : 𝔸ˣ) : 𝔸))) = _
    rw [map_one, inv_one, one_mul]
    rfl
  simpa only [Function.comp_def, heq, one_apply_eq_self, p, subspaceProj_coe]
    using p.hasFDerivAt.comp_hasDerivAt 0 h

private theorem continuousAt_of_hasDerivAt_val {γ : ℝ → G} {X : 𝔸}
    (hγ : HasDerivAt (valG ∘ γ) X 0) : ContinuousAt γ 0 :=
  (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).continuousAt_iff.2 hγ.continuousAt

/-- An ambient derivative through the identity determines the manifold
derivative of the curve for the exponential charts. -/
theorem hasMFDerivAt_of_hasDerivAt_toUnits {γ : ℝ → G} {X : R.lieAlgebra}
    (h₀ : γ 0 = 1) (hγ : HasDerivAt (valG ∘ γ) (X : 𝔸) 0) :
    letI := R.expChartedSpace
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X) := by
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  refine ⟨R.continuousAt_of_hasDerivAt_val hγ, ?_⟩
  simp only [writtenInExtChartAt, h₀, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
    extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, Set.range_id, id_eq]
  change HasFDerivWithinAt (R.expChart 1 ∘ γ)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X) Set.univ 0
  exact (R.hasDerivAt_expChart_one h₀ hγ).hasFDerivAt.hasFDerivWithinAt

/-- The exponential curve has its prescribed ambient initial velocity. -/
theorem hasDerivAt_toUnits_exp_smul (X : R.lieAlgebra) :
    HasDerivAt (fun t : ℝ => valG (R.exp (t • X))) (X : 𝔸) 0 := by
  simpa only [coe_toUnits_exp, SetLike.val_smul, zero_smul, NormedSpace.exp_zero, one_mul]
    using hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : 𝔸) 0

local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance : LieGroup I ∞ G := R.lieGroup ∞
local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- In the exponential chart the differential of group conjugation is ambient
conjugation restricted to the real Lie algebra. -/
theorem groupTangentConjugation_eq_adjoint (g : G) (X : R.lieAlgebra) :
    groupTangentConjugation I g X = R.adjoint g X := by
  let γ : ℝ → G := fun t => R.exp (t • X)
  let f : G → G := fun z => g * z * g⁻¹
  have h₀ : γ 0 = 1 := by simp [γ]
  have hγ := R.hasDerivAt_toUnits_exp_smul X
  have hd : HasDerivAt (valG ∘ (f ∘ γ)) ((R.adjoint g X : R.lieAlgebra) : 𝔸) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) (valG g)).mul hγ).mul
      (hasDerivAt_const (0 : ℝ) (valG g⁻¹))
    convert h using 1
    · funext t
      simp only [Function.comp_apply, f, γ, map_mul, Units.val_mul, Pi.mul_apply]
    · simp [coe_adjoint_apply]
  have hf : ContMDiff I I ∞ f :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hdf : HasMFDerivAt I I f (γ 0) (groupTangentConjugation I g) := by
    rw [h₀]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := hdf.comp 0 (R.hasMFDerivAt_of_hasDerivAt_toUnits h₀ hγ)
  have h₂ := R.hasMFDerivAt_of_hasDerivAt_toUnits (γ := f ∘ γ)
    (X := R.adjoint g X) (by simp [f, h₀]) hd
  have he := h₁.mfderiv.symm.trans h₂.mfderiv
  have he' : (groupTangentConjugation I g ∘L
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X) 1 =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (R.adjoint g X) 1 :=
    congrArg (fun L : ℝ →L[ℝ] R.lieAlgebra => L 1) he
  change groupTangentConjugation I g ((1 : ℝ) • X) = (1 : ℝ) • R.adjoint g X at he'
  simpa only [one_smul] using he'

private theorem continuousLieAdjoint_eq_bracket (X Y : R.lieAlgebra) :
    continuousLieAdjoint (G := G) I X Y = ⁅X, Y⁆ := by
  let γ : ℝ → G := fun t => R.exp (t • X)
  have h₀ : γ 0 = 1 := by simp [γ]
  have hγ := R.hasDerivAt_toUnits_exp_smul X
  have hchart : HasDerivAt (extChartAt I (1 : G) ∘ γ) X 0 :=
    R.hasDerivAt_expChart_one h₀ hγ
  have had := hasDerivAt_groupTangentConjugation I h₀
    (R.continuousAt_of_hasDerivAt_val hγ) hchart
  let ev : (R.lieAlgebra →L[ℝ] R.lieAlgebra) →L[ℝ] 𝔸 :=
    R.lieAlgebra.toSubmodule.subtypeL.comp (ContinuousLinearMap.apply ℝ _ Y)
  have ht := ev.hasFDerivAt.comp_hasDerivAt 0 had
  have hInv : HasDerivAt (fun t => valG ((γ t)⁻¹)) (-(X : 𝔸)) 0 := by
    simpa only [γ, smul_neg, exp_neg, NegMemClass.coe_neg] using
      R.hasDerivAt_toUnits_exp_smul (-X)
  have hProd := (hγ.mul (hasDerivAt_const (0 : ℝ) (Y : 𝔸))).mul hInv
  have hb : HasDerivAt (fun t => valG (γ t) * (Y : 𝔸) * valG ((γ t)⁻¹))
      ((⁅X, Y⁆ : R.lieAlgebra) : 𝔸) 0 := by
    convert hProd using 1
    simp only [h₀, Pi.mul_apply, zero_smul, exp_zero, map_one, Units.val_one, one_mul, inv_one,
      mul_zero, add_zero, mul_one, mul_neg, ← sub_eq_add_neg,
      LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  have ht' : HasDerivAt (fun t => valG (γ t) * (Y : 𝔸) * valG ((γ t)⁻¹))
      (continuousLieAdjoint (G := G) I X Y : 𝔸) 0 := by
    change HasDerivAt
      (fun t => ((show R.lieAlgebra from groupTangentConjugation I (γ t) Y) : 𝔸))
      (continuousLieAdjoint (G := G) I X Y : 𝔸) 0 at ht
    simpa only [R.groupTangentConjugation_eq_adjoint, coe_adjoint_apply, map_inv] using ht
  exact Subtype.ext (ht'.unique hb)

/-- In the exponential chart the ambient real Lie algebra is the tangent Lie algebra. -/
def expChartLieEquiv : R.lieAlgebra ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G where
  toFun X := X
  invFun X := X
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := by
    intro X Y
    exact (R.continuousLieAdjoint_eq_bracket X Y).symm.trans
      (continuousLieAdjoint_apply (G := G) I X Y)

end Langlands.RealReductive.RealReductiveGroup
