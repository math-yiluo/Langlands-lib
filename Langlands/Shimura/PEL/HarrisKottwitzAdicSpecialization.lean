import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel
import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecializationNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaCohomology

/-! # Specialization of Harris adic cohomology -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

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
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
open Langlands.Shimura.PEL.HarrisKottwitz

private theorem CMHarrisCoefficientModel.annihilator_ne_zero
    {F : Type} [Field F] [NumberField F] {v : Global.FinitePlace F}
    {Y : Over (Spec (.of F))} {R : Type} [CommRing R] {T : ℕᵒᵖ ⥤ ModuleSheaf Y.left R}
    (M : CMHarrisCoefficientModel v Y T) (r : ℕᵒᵖ) : M.annihilator r ≠ 0 := by
  intro hzero
  exact M.annihilator_notMem r (by simp [hzero])

private theorem CMHarrisCoefficientModel.annihilator_isUnit
    {F : Type} [Field F] [NumberField F] {v : Global.FinitePlace F}
    {Y : Over (Spec (.of F))} {R : Type} [CommRing R] {T : ℕᵒᵖ ⥤ ModuleSheaf Y.left R}
    (M : CMHarrisCoefficientModel v Y T) (r : ℕᵒᵖ) :
    IsUnit (M.annihilator r : CMIntegralTraitRing v) := by
  have hu := IsLocalization.map_units (CMIntegralTraitRing v)
    (⟨(M.annihilator r : 𝓞 F), M.annihilator_notMem r⟩ : v.asIdeal.primeCompl)
  simpa only [map_natCast] using hu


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
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

local notation "π" => (cmGeometricProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).app U
local notation "geometricOver" => (cmGeometricOverTower D C preservation composition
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
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "system" => cmHarrisCoefficientSystem D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry hRigid
local notation "galoisAction" => cmHarrisGeometricGaloisCohomologyAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid


local notation "geometricSystem" => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
  existence geometry hRigid
local notation "ellAdic" => cmHarrisEllAdicCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ existence geometry hRigid

variable (M : CMHarrisCoefficientModel v levelOver system)

local notation "f" => M.model.hom
local notation "j" => M.genericInclusion
local notation "Xs" => placeGeometricSpecialFibre v f
local notation "Hs" => M.coefficients ⋙ inverseImage (placeGeometricSpecialProjection v f) Rcoeff ⋙
  cohomology Xs Rcoeff degree
local notation "Galois" => Field.absoluteGaloisGroup F
local notation "forgetGalois" => Action.forget (ModuleCat.{0} Rcoeff) Galois
local notation "Hη" => galoisAction degree ⋙ forgetGalois
local notation "φs" t:max => placeGeometricSpecialFrobeniusNatTrans v f M.coefficients degree t
local notation "frob" => localRestriction v
  (chosenClosureEmbedding (FinitePlace.embedding (K := F) v)) (geometricFrobeniusLift v)

private theorem modelGeometricPullback :
    IsPullback (π ≫ j) (geometricOver).hom f (placeGeometricGenericPoint v) := by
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

local notation "sq" => modelGeometricPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M

variable (degree : ℕ) [HasDerivedCategory.{wS} (ModuleSheaf Xbar Rcoeff)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} Rcoeff)]

attribute [local instance] HasDerivedCategory.standard

private def geometricCoefficientComparison :
    geometricSystem ≅ M.coefficients ⋙ inverseImage (π ≫ j) Rcoeff :=
  (Functor.isoWhiskerRight M.genericComparison (inverseImage π Rcoeff)).symm ≪≫
    Functor.associator M.coefficients (inverseImage j Rcoeff) (inverseImage π Rcoeff) ≪≫
    Functor.isoWhiskerLeft M.coefficients (projectionInverseImageIso Rcoeff j (π ≫ j) π rfl)

local notation "eCoeff" => geometricCoefficientComparison D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M

private def cohomologyDiagramComparison :
    Hη ≅ geometricSystem ⋙ cohomology Xbar Rcoeff degree :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro r s b
    simpa only [Functor.comp_map, Action.forget_map, Iso.refl_hom, Category.comp_id,
      Category.id_comp] using
        cmHarrisGeometricGaloisCohomologyAction_map_hom D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm
          existence geometry hRigid degree b)

/-- The actual Harris Galois cohomology diagram and the special-fibre diagram
are identified by smooth proper specialization with the model coefficients. -/
def cmHarrisCohomologySpecializationNatIso : Hη ≅ Hs := by
  have : Smooth f := M.smooth
  have : IsProper f := M.proper
  exact cohomologyDiagramComparison D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ ℓ existence geometry hRigid degree ≪≫
    Functor.isoWhiskerRight eCoeff (cohomology Xbar Rcoeff degree) ≪≫
    Functor.associator M.coefficients (inverseImage (π ≫ j) Rcoeff) (cohomology Xbar Rcoeff degree) ≪≫
    placeGeometricSpecializationNatIso v f sq M.coefficients M.annihilator
      M.annihilator_ne_zero M.annihilator_isUnit M.finiteLocallyConstant M.annihilated degree

local notation "eStage" => cmHarrisCohomologySpecializationNatIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M degree

private theorem cohomologySpecializationStage_equivariant (t : ℕ) (r : ℕᵒᵖ) :
    (((galoisAction degree).obj r).ρ (frob ^ t)).asHom ≫ (eStage).hom.app r =
      (eStage).hom.app r ≫ (φs t).app r := by
  have : Smooth f := M.smooth
  have : IsProper f := M.proper
  have hh := cmHarrisLevelSpecializationIso_geometricFrobenius D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U v f j M.genericPullback ρ ℓ existence geometry
    hRigid r (M.coefficients.obj r) (M.genericComparison.app r) (M.annihilator_notMem r)
    (M.finiteLocallyConstant r) (M.annihilated r) degree t
  have he : (eStage).hom.app r = (cmHarrisLevelSpecializationIso D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U v f j M.genericPullback ρ ℓ existence geometry
      hRigid r (M.coefficients.obj r) (M.genericComparison.app r) (M.annihilator_notMem r)
      (M.finiteLocallyConstant r) (M.annihilated r) degree).hom := by
    simp only [cmHarrisCohomologySpecializationNatIso, cohomologyDiagramComparison,
      geometricCoefficientComparison, placeGeometricSpecializationNatIso, Iso.trans_hom,
      NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.isoWhiskerRight_hom, Iso.symm_hom,
      Functor.whiskerRight_app, Functor.associator_hom_app, Iso.refl_hom, Category.id_comp,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← CategoryTheory.Functor.map_comp_assoc]
    rfl
  have hop : (φs t).app r = placeGeometricSpecialFrobeniusOperator v f (M.coefficients.obj r) degree t := rfl
  rw [he, hop]
  exact hh

/-- Specialization of the underlying ℓ-adic module at a Harris level. -/
def cmHarrisEllAdicSpecializationIso : (ellAdic degree).V ≅ limit Hs :=
  preservesLimitIso forgetGalois (galoisAction degree) ≪≫ lim.mapIso eStage

local notation "eEll" => cmHarrisEllAdicSpecializationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M degree

/-- Global geometric Frobenius on the actual ℓ-adic limit specializes to the
limit of the closed-fibre Frobenius pullbacks. -/
theorem cmHarrisEllAdicSpecializationIso_geometricFrobenius (t : ℕ) :
    ((ellAdic degree).ρ (frob ^ t)).asHom ≫ (eEll).hom =
      (eEll).hom ≫ limMap (φs t) := by
  have hπ (r : ℕᵒᵖ) : (eEll).hom ≫ limit.π Hs r =
      (limit.π (galoisAction degree) r).hom ≫ (eStage).hom.app r := by
    simp [cmHarrisEllAdicSpecializationIso, Category.assoc]
  change (((limit (galoisAction degree)).ρ (frob ^ t)).asHom ≫ (eEll).hom) =
    (eEll).hom ≫ limMap (φs t)
  apply limit.hom_ext
  intro r
  rw [Category.assoc, hπ, (limit.π (galoisAction degree) r).comm_assoc,
    cohomologySpecializationStage_equivariant D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M degree t r,
    Category.assoc, limMap_π, reassoc_of% (hπ r)]

variable (lam : FinitePlacesAbove K ℓ)

local notation "Λ" => FiniteCompletion K lam.1
local notation "lambdaCoh" => cmHarrisLambdaCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ ℓ existence geometry hRigid lam degree

/-- Scalar extension of specialization to the actual Harris λ-adic
cohomology module. -/
def cmHarrisLambdaSpecializationIso :
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    (lambdaCoh).V ≅ ModuleCat.of Λ (Λ ⊗[Rcoeff] (limit Hs : ModuleCat Rcoeff)) :=
  let := harrisCoefficientComponentAlgebra K ℓ lam
  ((eEll).toLinearEquiv.baseChange Rcoeff Λ _ _).toModuleIso

local notation "eLambda" => cmHarrisLambdaSpecializationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M degree lam

/-- On λ-adic cohomology the global Frobenius power specializes to the
scalar extension of the operator on the special-fibre inverse limit. -/
theorem cmHarrisLambdaSpecializationIso_geometricFrobenius (t : ℕ) :
    letI := harrisCoefficientComponentAlgebra K ℓ lam
    (eLambda).hom.hom.comp (((lambdaCoh).ρ (frob ^ t)).asHom.hom) =
      ((limMap (φs t)).hom.baseChange Λ).comp (eLambda).hom.hom := by
  let := harrisCoefficientComponentAlgebra K ℓ lam
  change ((eEll).hom.hom.baseChange Λ).comp
        (((ellAdic degree).ρ (frob ^ t)).asHom.hom.baseChange Λ) =
    ((limMap (φs t)).hom.baseChange Λ).comp ((eEll).hom.hom.baseChange Λ)
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  exact congrArg (fun g : (ellAdic degree).V ⟶ limit Hs => g.hom.baseChange Λ)
    (cmHarrisEllAdicSpecializationIso_geometricFrobenius D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U v ρ ℓ existence geometry hRigid M degree t)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
