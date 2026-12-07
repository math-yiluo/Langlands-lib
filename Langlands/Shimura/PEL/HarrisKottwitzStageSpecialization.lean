import Langlands.Shimura.PEL.HarrisKottwitzAdicSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzGeometricModelTransition
import Langlands.Shimura.PEL.HarrisTaylorCMNormalStageTrace

/-! # Specialization of the stage maps of the Harris tower -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz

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
  (U : SmallCMLevel D)


local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U
local notation "πU" U:max => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "geometricOver" U:max => (cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)

attribute [local instance] CMHarrisCoefficientModel.smooth CMHarrisCoefficientModel.proper

/-! ## Specialization at one level -/

section Level

variable (U : SmallCMLevel D) (M : CMHarrisCoefficientModel v (levelOver U) (systemAt U))

/-- The annihilators of a coefficient model are nonzero. -/
theorem cmHarrisCoefficientModel_annihilator_ne_zero (r : ℕᵒᵖ) : M.annihilator r ≠ 0 := by
  intro hzero
  exact M.annihilator_notMem r (by simp [hzero])

/-- The annihilators of a coefficient model are units in the trait ring. -/
theorem cmHarrisCoefficientModel_annihilator_isUnit (r : ℕᵒᵖ) :
    IsUnit (M.annihilator r : CMIntegralTraitRing v) := by
  have hu := IsLocalization.map_units (CMIntegralTraitRing v)
    (⟨(M.annihilator r : 𝓞 F), M.annihilator_notMem r⟩ : v.asIdeal.primeCompl)
  simpa only [map_natCast] using hu

/-- The geometric level is the pullback of the model to the geometric generic point. -/
theorem cmHarrisCoefficientModel_geometricPullback :
    IsPullback ((πU U) ≫ M.genericInclusion) (geometricOver U).hom M.model.hom
      (placeGeometricGenericPoint v) := by
  have hbase : cmGeometricFieldMap (F := F) ≫ cmIntegralTraitGenericMap v =
      placeGeometricGenericPoint v := by
    change Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (CMIntegralTraitRing v) F)) =
      Spec.map (CommRingCat.ofHom
        ((algebraMap F (AlgebraicClosure F)).comp (algebraMap (CMIntegralTraitRing v) F)))
    rw [← Spec.map_comp]
    rfl
  rw [← hbase]
  exact (cmGeometricSchemeTower_isPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U).paste_horiz M.genericPullback

variable (degree : ℕ) [HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

set_option maxRecDepth 20000 in
/-- The component of `cmHarrisCohomologySpecializationNatIso` at a stage is the
comparison of coefficients followed by the place specialization isomorphism. -/
theorem cmHarrisCohomologySpecializationNatIso_hom_app (r : ℕᵒᵖ) :
    (cmHarrisCohomologySpecializationNatIso D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U v ρ ℓ existence geometry (hRigid U) M
        degree).hom.app r =
      (cohomology (Xbar U) Rcoeff degree).map
          (geometricModelComparison (πU U) M.genericInclusion (M.genericComparison.app r)).hom ≫
        (placeGeometricSpecializationIso v M.model.hom
          (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U M)
          (M.coefficients.obj r)
          (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U M r)
          (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U M r)
          (M.finiteLocallyConstant r) (M.annihilated r) degree).hom :=
  rfl

end Level

/-! ## The stage maps on the special fibres -/

section SpecialStage

variable [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

/-- Let `MU`, `MV` be coefficient models at `v` of levels `U`, `V`, let `Φ : MU ⟶ MV` be a
morphism of models over the trait and `a : Φ^* 𝓜V_k ⟶ 𝓜U_k` a map of stage-`k` model
coefficients. The stage map on the geometric special fibres is the mixed pullback along the
induced map of geometric special fibres with coefficient map `a`. -/
def cmHarrisSpecialStageMap {U V : SmallCMLevel D}
    (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
    (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
    (Φ : MU.model.left ⟶ MV.model.left) (hΦ : Φ ≫ MV.model.hom = MU.model.hom) (k : ℕᵒᵖ)
    (a : (inverseImage Φ Rcoeff).obj (MV.coefficients.obj k) ⟶ MU.coefficients.obj k)
    (degree : ℕ) :
    (cohomology (placeGeometricSpecialFibre v MV.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MV.model.hom) Rcoeff).obj
          (MV.coefficients.obj k)) ⟶
      (cohomology (placeGeometricSpecialFibre v MU.model.hom) Rcoeff degree).obj
        ((inverseImage (placeGeometricSpecialProjection v MU.model.hom) Rcoeff).obj
          (MU.coefficients.obj k)) :=
  modelMixedPullback a degree (placeGeometricSpecialFibreMap v MV.model.hom MU.model.hom Φ hΦ)
    (placeGeometricSpecialFibreMap_over v MV.model.hom MU.model.hom Φ hΦ)

end SpecialStage

/-! ## Specialization of the stage maps -/

section Stage

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "arr" f:max k:max => cmScaledGaloisArrow D ℓ ρ f (𝟙 k) 1
local notation "arithmeticCoefficients" => cmHarrisScaledArithmeticGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
  geometry hRigid
local notation "eStage" U:max M:max degree:max => cmHarrisCohomologySpecializationNatIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence
  geometry (hRigid U) M degree

/-- Let `f : X ⟶ Y` be a morphism of scaled levels and let `MX`, `MY` be coefficient models
at `v` of the levels of `X` and `Y`. Let `Φ : MX ⟶ MY` be a morphism of models over the
trait which restricts on generic fibres to the tower map of `f`, and let
`a : Φ^* 𝓜Y_k ⟶ 𝓜X_k` restrict on the generic fibre of `MX` to the stage-`k` coefficient
transition of `f`, read through the generic comparisons of the two models. Then at the stage
`k`, the stage map of `f` is carried by the specialization isomorphisms of `X` and `Y` to the
mixed pullback along the induced map of geometric special fibres with coefficient map `a`. -/
theorem cmHarrisScaledStageConj_specialization (degree : ℕ) {X Y : CMScaledLevel D ρ ℓ}
    (f : X ⟶ Y) (k : ℕᵒᵖ)
    (MX : CMHarrisCoefficientModel v (levelOver X.level) (systemAt X.level))
    (MY : CMHarrisCoefficientModel v (levelOver Y.level) (systemAt Y.level))
    (Φ : MX.model.left ⟶ MY.model.left) (hΦ : Φ ≫ MY.model.hom = MX.model.hom)
    (hA : MX.genericInclusion ≫ Φ = (schemes).map f.hom ≫ MY.genericInclusion)
    (a : (inverseImage Φ Rcoeff).obj (MY.coefficients.obj k) ⟶ MX.coefficients.obj k)
    (ha : (inverseImage MX.genericInclusion Rcoeff).map a =
      (projectionInverseImageIso Rcoeff Φ ((schemes).map f.hom ≫ MY.genericInclusion)
          MX.genericInclusion hA).hom.app (MY.coefficients.obj k) ≫
        (projectionInverseImageIso Rcoeff MY.genericInclusion
          ((schemes).map f.hom ≫ MY.genericInclusion) ((schemes).map f.hom) rfl).inv.app
          (MY.coefficients.obj k) ≫
        (inverseImage ((schemes).map f.hom) Rcoeff).map (MY.genericComparison.app k).hom ≫
        (arithmeticCoefficients).map (arr f k) ≫ (MX.genericComparison.app k).inv) :
    ((cmHarrisScaledStageConj D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid degree
        f).app k).hom ≫ (eStage X.level MX degree).hom.app k =
      (eStage Y.level MY degree).hom.app k ≫
        cmHarrisSpecialStageMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid MX MY Φ hΦ
          k a degree := by
  have hT : (πU X.level) ≫ (schemes).map f.hom =
      ((cmScaledGeometricGaloisSchemes D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ).map (arr f k)).unop ≫ (πU Y.level) :=
    diagramProjection_square (cmScaledGeometricGaloisProjection D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ℓ ρ) (arr f k)
  have hΦs : ((cmScaledGeometricGaloisSchemes D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ ρ).map (arr f k)).unop ≫
        (geometricOver Y.level).hom = (geometricOver X.level).hom := by
    rw [cmScaledGeometricGaloisSchemes_map, cmGeometricGaloisMap_app_one, Category.id_comp]
    exact Over.w ((cmGeometricOverTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q).map f.hom)
  have h1 := geometricModelTransition_cohomology hA hT (MX.genericComparison.app k)
    (MY.genericComparison.app k) ((arithmeticCoefficients).map (arr f k)) a ha degree
  have h2 := placeGeometricSpecializationIso_modelNaturality v MY.model.hom MX.model.hom Φ hΦ
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid Y.level MY)
    (cmHarrisCoefficientModel_geometricPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid X.level MX)
    _ (geometricModel_comm hA hT) hΦs a
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid Y.level MY k)
    (cmHarrisCoefficientModel_annihilator_ne_zero D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid X.level MX k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid Y.level MY k)
    (cmHarrisCoefficientModel_annihilator_isUnit D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid X.level MX k)
    (MY.finiteLocallyConstant k) (MX.finiteLocallyConstant k) (MY.annihilated k)
    (MX.annihilated k) degree
  unfold cmHarrisSpecialStageMap
  rw [cmHarrisScaledStageConj_app_hom, cmHarrisCohomologySpecializationNatIso_hom_app,
    cmHarrisCohomologySpecializationNatIso_hom_app]
  simp only [Category.assoc]
  rw [← h2]
  exact (reassoc_of% h1) _

end Stage

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
