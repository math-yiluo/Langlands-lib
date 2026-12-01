import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs
import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionModels
import Langlands.Cohomology.EtaleSmoothProperInertia.Statement

/-! # Good-reduction unramifiedness of a Harris CM level from smooth proper models

The theorem `cmHarrisKottwitzGoodReductionUnramified_of_models` derives the published
`CMHarrisKottwitzGoodReductionUnramifiedStatement` from two statements: the existence of smooth
proper models of the level with extended torsion coefficients
(`CMHarrisGoodReductionModelsStatement`) and the triviality of inertia on the cohomology of a
variety with such a model (`SmoothProperModelInertiaStatement`). See
`HarrisTaylorCMGoodReductionUnramifiedReduction.md`.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- **Good-reduction unramifiedness from smooth proper models.** Suppose there is a finite set
`S₀` of rational places such that for each place `v` of `F` above a place `p ∉ S₀`, each
coefficient prime `ℓ ≠ p` and each torsion stage `r`, there is a smooth proper model of `S_U`
over `O_(v)` on which the `r`-th stage of Harris's coefficient system extends as a finite
locally constant sheaf killed by an integer prime to `v` (`CMHarrisGoodReductionModelsStatement`).
If inertia acts trivially on the cohomology of the geometric generic fibre of such a model
(`SmoothProperModelInertiaStatement`), then the same `S₀` witnesses
`CMHarrisKottwitzGoodReductionUnramifiedStatement`. -/
theorem cmHarrisKottwitzGoodReductionUnramified_of_models
    (hmodels : CMHarrisGoodReductionModelsStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U)
    (hspec : SmoothProperModelInertiaStatement.{wS, wR}) :
    CMHarrisKottwitzGoodReductionUnramifiedStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U := by
  intro hdiv hn
  obtain ⟨S₀, hS₀⟩ := hmodels hdiv hn
  refine ⟨S₀, fun p hp v ℓ _ _ lam hℓ i => ?_⟩
  apply cmHarrisLambdaCohomologyUnramifiedAt_of_stages
  intro r x
  obtain ⟨𝒳, f, j, 𝓜, N, hsm, hpr, hpb, hlc, hN, hNv, he⟩ := hS₀ p hp v ℓ hℓ r
  ext1
  refine (cmHarrisGeometricGaloisCohomologyAction_obj_ρ D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ ℓ
    (harrisCoefficientPrime ℓ) (harrisCoefficientPrime_ne_zero ℓ) existence geometry
    (hRigid U) i r (localRestriction v.1
      (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v.1)) x.val)).trans ?_
  rw [cmHarrisGeometricCoefficientGaloisIso_hom_app]
  exact @hspec F _ _ v.1 _ 𝒳 _ _ f j hsm hpr hpb _ _
    (cmGeometricSchemeTower_isPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U)
    (fun σ => (cmGeometricGaloisMap D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q σ).app U)
    (fun σ => cmGeometricGaloisMap_app_projection D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q σ U)
    (fun σ => cmGeometricGaloisMap_app_structure D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q σ U)
    (HarrisCoefficientIntegers K ℓ) _ 𝓜 N hlc hN hNv _ he _ _ i x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
