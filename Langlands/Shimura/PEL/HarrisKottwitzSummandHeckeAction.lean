import Langlands.Representation.Twist.AlgebraProof
import Langlands.Shimura.PEL.HarrisKottwitzHeckeIntegration
import Langlands.Shimura.Unitary.SimilitudeAutomorphicJointRealization
import Langlands.Shimura.Unitary.SimilitudeAutomorphicTensorFactors

/-! # The finite Hecke integral on a realized automorphic tensor product -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "L2" => Lp ℂ 2 (canonicalMeasure ℚ G)

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {J : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (T : D.AutomorphicTensorFactors C J.toForms)

/-- In the Hilbert space, a finite translation acts on the finite tensor factor. -/
theorem AutomorphicTensorFactors.finiteTranslation_realization
    (g : Gf) (t : T.archimedean ⊗[ℂ] T.finite) :
    canonicalL2BoundedRightAction hG
        (AdelicGroupPoints.ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm g))
        (T.realization t).val =
      (T.realization ((T.finiteAction g).lTensor T.archimedean t)).val := by
  obtain ⟨y, hy, hyForms⟩ := J.finiteTransport g (T.realization t)
  have hyTensor : y = T.realization ((T.finiteAction g).lTensor T.archimedean t) :=
    J.injective (hyForms.trans (T.intertwinesFinite g t).symm)
  exact hy.symm.trans (congrArg Subtype.val hyTensor)

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

/-- On a pure tensor with a finite level-fixed vector, integration of the
weighted finite test is the Hecke action on the inverse-scale finite factor. -/
theorem AutomorphicTensorFactors.integral_finiteWeightedHecke_smul_realization
    {K : Subgroup Gf} (hK : IsOpen (K : Set Gf))
    (mf : Measure Gf) [mf.IsMulLeftInvariant] (hmf : mf (K : Set Gf) = 1)
    (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ) (a : LevelHeckeAlgebra ℂ K)
    (u : T.archimedean)
    (v : Langlands.fixedVectors (twist (finiteScaleTwistCharacter σ χ)⁻¹ T.finiteAction) K) :
    (∫ g, finiteWeightedTest σ χ (toComplexFunction a) g •
        canonicalL2BoundedRightAction hG
          (AdelicGroupPoints.ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm g))
          (T.realization (u ⊗ₜ[ℂ] (v : T.finite))).val ∂mf) =
      (T.realization (u ⊗ₜ[ℂ] (↑(a • v) : T.finite))).val := by
  let := D.finite_rat
  let θ := finiteScaleTwistCharacter σ χ
  let π := twist θ⁻¹ T.finiteAction
  let j : T.finite →ₗ[ℂ] L2 :=
    (V ⊓ canonicalL2FiniteSubmodule hG K₀).subtype ∘ₗ T.realization.toLinearMap ∘ₗ
      TensorProduct.mk ℂ T.archimedean T.finite u
  refine (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)).trans
    (integral_finiteWeightedHecke_smul_apply σ hK mf hmf χ a π j v)
  apply congrArg (fun w : L2 => finiteWeightedTest σ χ (toComplexFunction a) g • w)
  calc
    _ = j (T.finiteAction g v) := by
      simpa only [j, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
        TensorProduct.mk_apply, LinearMap.lTensor_tmul] using
        AutomorphicTensorFactors.finiteTranslation_realization D C T g (u ⊗ₜ[ℂ] (v : T.finite))
    _ = j (twist θ π g v) := by
      rw [show twist θ π = T.finiteAction from twist_twist_inv θ T.finiteAction]

end Langlands.Shimura.CentralSimpleUnitaryData
