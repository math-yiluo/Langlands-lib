import Langlands.Shimura.PEL.HarrisKottwitzStageSpecialization
import Langlands.Shimura.PEL.HarrisKottwitzModelNormalTorsor
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariants

/-! # Specialization of λ-adic transporter pullback -/

noncomputable section

universe wS wR

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.CategoryTheory.StagewiseTrace
open Langlands.Shimura.SmallLevelGaloisTower

private theorem conjugate_limit_comm {J B G : Type*} [Category J] [Category B] [Group G]
    [HasLimitsOfShape J B] {P Q : J ⥤ Action B G} {P' Q' : J ⥤ B}
    (T : Q ⟶ P) (eP : P ⋙ Action.forget B G ≅ P') (eQ : Q ⋙ Action.forget B G ≅ Q') :
    (Action.forget B G).map (lim.map T) ≫
        (preservesLimitIso (Action.forget B G) P ≪≫ lim.mapIso eP).hom =
      (preservesLimitIso (Action.forget B G) Q ≪≫ lim.mapIso eQ).hom ≫
        lim.map (eQ.inv ≫ Functor.whiskerRight T (Action.forget B G) ≫ eP.hom) := by
  simp only [forget_map_lim_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

private theorem scaled_baseChange_comm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q P' Q' : ModuleCat.{0} R}
    {t : Q ⟶ P} {t' : Q' ⟶ P'} {iP : P ⟶ P'} {iQ : Q ⟶ Q'}
    (weight : S) (comm : t ≫ iP = iQ ≫ t') :
    (iP.hom.baseChange S).comp (weight • t.hom.baseChange S) =
      (weight • t'.hom.baseChange S).comp (iQ.hom.baseChange S) := by
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, ← LinearMap.baseChange_comp]
  exact congrArg (fun g : Q ⟶ P' => weight • g.hom.baseChange S) comm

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

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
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

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable {X Y : CMScaledLevel D ρ ℓ} (f : X ⟶ Y)
  (MX : CMHarrisCoefficientModel v (levelOver X.level) (systemAt X.level))
  (MY : CMHarrisCoefficientModel v (levelOver Y.level) (systemAt Y.level))
  (Φ : MX.model.left ⟶ MY.model.left)
  (hA : MX.genericInclusion ≫ Φ = (schemes).map f.hom ≫ MY.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth

local notation "arithmeticCoefficients" => cmHarrisScaledArithmeticGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence
  geometry hRigid

private def genericTransporterCoefficient (k : ℕᵒᵖ) :
    (inverseImage MX.genericInclusion Rcoeff).obj ((inverseImage Φ Rcoeff).obj
      (MY.coefficients.obj k)) ⟶ (inverseImage MX.genericInclusion Rcoeff).obj
        (MX.coefficients.obj k) :=
  (projectionInverseImageIso Rcoeff Φ ((schemes).map f.hom ≫ MY.genericInclusion)
      MX.genericInclusion hA).hom.app (MY.coefficients.obj k) ≫
    (projectionInverseImageIso Rcoeff MY.genericInclusion
      ((schemes).map f.hom ≫ MY.genericInclusion) ((schemes).map f.hom) rfl).inv.app
      (MY.coefficients.obj k) ≫
    (inverseImage ((schemes).map f.hom) Rcoeff).map (MY.genericComparison.app k).hom ≫
    (arithmeticCoefficients).map (cmScaledGaloisArrow D ℓ ρ f (𝟙 k) 1) ≫
    (MX.genericComparison.app k).inv

local notation "genericCoefficient" => genericTransporterCoefficient D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY Φ hA

private theorem modelTransporterCoefficient_exists (k : ℕᵒᵖ) :
    ∃ a : (inverseImage Φ Rcoeff).obj (MY.coefficients.obj k) ⟶ MX.coefficients.obj k,
      (inverseImage MX.genericInclusion Rcoeff).map a = genericCoefficient k :=
  (inverseImage_map_bijective_of_smoothTrait (levelOver X.level).hom MX.model.hom
    MX.genericInclusion
    (cmHarrisCoefficientModel_traitPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid X.level MX)
    (MX.finiteLocallyConstant k)).surjective _

local notation "coeffExists" => modelTransporterCoefficient_exists D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY Φ hA

/-- The extension of the scaled transporter coefficient map to the trait model at stage `k`. -/
def cmHarrisModelTransporterCoefficient (k : ℕᵒᵖ) :
    (inverseImage Φ Rcoeff).obj (MY.coefficients.obj k) ⟶ MX.coefficients.obj k :=
  (coeffExists k).choose

local notation "modelCoefficient" => cmHarrisModelTransporterCoefficient D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  f MX MY Φ hA

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS} (ModuleSheaf (Xbar U) Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

variable (degree : ℕ)

local notation "Hs" M:max => (M).coefficients ⋙
  inverseImage (placeGeometricSpecialProjection v (M).model.hom) Rcoeff ⋙
  cohomology (placeGeometricSpecialFibre v (M).model.hom) Rcoeff degree
local notation "eStage" U:max M:max => cmHarrisCohomologySpecializationNatIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M degree
local notation "stageMap" => cmHarrisScaledStageConj D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid degree f
local notation "forgetGalois" => Action.forget (ModuleCat.{0} Rcoeff) (Field.absoluteGaloisGroup F)

/-- Pullback by the scaled transporter on the diagram of geometric special-fibre cohomology.
Its stages are identified with the mixed pullbacks by
`cmHarrisSpecialTransporterNatTrans_app`. -/
def cmHarrisSpecialTransporterNatTrans : Hs MY ⟶ Hs MX :=
  let T := stageMap
  (eStage Y.level MY).inv ≫ Functor.whiskerRight T forgetGalois ≫
    (eStage X.level MX).hom

local notation "specialPullback" => cmHarrisSpecialTransporterNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY degree

/-- Each component is pullback along the morphism of geometric special fibres with the
extended coefficient map. -/
theorem cmHarrisSpecialTransporterNatTrans_app
    (hΦ : Φ ≫ MY.model.hom = MX.model.hom) (k : ℕᵒᵖ) :
    (specialPullback).app k =
      cmHarrisSpecialStageMap D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v ρ ℓ existence geometry hRigid MX MY Φ hΦ k
        (modelCoefficient k) degree := by
  have hcomm := cmHarrisScaledStageConj_specialization D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid degree f k
    MX MY Φ hΦ hA (modelCoefficient k) (coeffExists k).choose_spec
  change (eStage Y.level MY).inv.app k ≫ ((stageMap).app k).hom ≫
    (eStage X.level MX).hom.app k = _
  rw [hcomm, Iso.inv_hom_id_app_assoc]

local notation "eEll" U:max M:max => cmHarrisEllAdicSpecializationIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M degree

private theorem specialTransporter_limit_comm :
    (lim.map (stageMap)).hom ≫ (eEll X.level MX).hom =
      (eEll Y.level MY).hom ≫ lim.map specialPullback := by
  let T := stageMap
  exact conjugate_limit_comm T (eStage X.level MX) (eStage Y.level MY)

variable (lam : FinitePlacesAbove K ℓ)

attribute [local instance] harrisCoefficientComponentAlgebra

local notation "Λ" => FiniteCompletion K lam.1
local notation "specialModule" M:max => Λ ⊗[Rcoeff] (limit (Hs M) : ModuleCat Rcoeff)
local notation "normalization" => (((m : ℕ) : Λ) ^ (Y.scale - X.scale))⁻¹

/-- The normalized pullback on λ-adic cohomology of the geometric special fibres. Extend
the inverse limit of the stage maps to `K_λ` and divide by `ℓ^(Y.scale - X.scale)`. -/
def cmHarrisSpecialTransporterLambdaPullback : specialModule MY →ₗ[Λ] specialModule MX :=
  normalization • (lim.map specialPullback).hom.baseChange Λ

local notation "specialLambdaPullback" => cmHarrisSpecialTransporterLambdaPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  f MX MY degree lam
local notation "eLambda" U:max M:max => cmHarrisLambdaSpecializationIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
  (hRigid U) M degree lam
local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid
  lam degree

private theorem transporter_map_normalization :
    ((Hlev).map f.hom.op).hom.hom =
      normalization • (lim.map stageMap).hom.hom.baseChange Λ := by
  cases X
  cases Y
  exact cmHarrisLambdaLevelCohomology_map_hom_hom D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam degree
    f.hom f rfl

/-- The specialization isomorphisms intertwine the λ-adic map of a transporter and the
normalized pullback on geometric special fibres. The components of the special-fibre map
are described by `cmHarrisSpecialTransporterNatTrans_app` for any lift over the trait. -/
theorem cmHarrisLambdaTransporter_specialization :
    (eLambda X.level MX).hom.hom.comp ((Hlev).map f.hom.op).hom.hom =
      (specialLambdaPullback).comp (eLambda Y.level MY).hom.hom := by
  let t := (lim.map stageMap).hom
  have hmap := transporter_map_normalization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid f degree lam
  have hcomm := specialTransporter_limit_comm D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY degree
  calc
    _ = (eLambda X.level MX).hom.hom.comp (normalization • t.hom.baseChange Λ) :=
      congrArg (fun T => (eLambda X.level MX).hom.hom.comp T) hmap
    _ = _ := scaled_baseChange_comm normalization hcomm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
