import Langlands.Shimura.PEL.HarrisKottwitzArithmeticTransporterDiagram
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientLiftedMaps
import Langlands.Shimura.PEL.HarrisKottwitzTransporterSpecialization

/-! # Transporter maps of the full Harris coefficient diagrams on trait models -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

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

local notation "fη" => (schemes).map f.hom
local notation "I" g:max => inverseImage g Rcoeff

/-- The generic comparison for the coefficients pulled back along the model transporter. -/
def cmHarrisTransporterGenericSourceIso :
    (MY.coefficients ⋙ I Φ) ⋙ I MX.genericInclusion ≅ (systemAt Y.level) ⋙ I fη :=
  Functor.associator MY.coefficients (I Φ) (I MX.genericInclusion) ≪≫
    Functor.isoWhiskerLeft MY.coefficients
      (projectionInverseImageIso Rcoeff Φ (fη ≫ MY.genericInclusion) MX.genericInclusion hA ≪≫
        (projectionInverseImageIso Rcoeff MY.genericInclusion (fη ≫ MY.genericInclusion) fη rfl).symm) ≪≫
    (Functor.associator MY.coefficients (I MY.genericInclusion) (I fη)).symm ≪≫
    Functor.isoWhiskerRight MY.genericComparison (I fη)

local notation "sourceIso" => cmHarrisTransporterGenericSourceIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY Φ hA
local notation "arithMap" => cmHarrisArithmeticTransporterNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid f
local notation "genericMap" => (sourceIso).hom ≫ arithMap ≫ MX.genericComparison.inv
local notation "pGeneric" => cmHarrisCoefficientModel_traitPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid X.level MX

/-- The scaled model transporter maps on coefficients assemble into a natural morphism. -/
def cmHarrisModelTransporterCoefficientNatTrans : MY.coefficients ⋙ I Φ ⟶ MX.coefficients :=
  finiteLocallyConstantNaturalExtension (levelOver X.level).hom MX.model.hom MX.genericInclusion
    pGeneric MX.finiteLocallyConstant genericMap

/-- At each stage the lifted natural morphism is the model coefficient map used by specialization. -/
theorem cmHarrisModelTransporterCoefficientNatTrans_app (k : ℕᵒᵖ) :
    (cmHarrisModelTransporterCoefficientNatTrans D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY Φ hA).app k =
    cmHarrisModelTransporterCoefficient D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v ρ ℓ existence geometry hRigid f MX MY Φ hA k := by
  apply finiteLocallyConstantNaturalExtension_app_eq
  let c := (projectionInverseImageIso Rcoeff Φ (fη ≫ MY.genericInclusion)
      MX.genericInclusion hA).hom.app (MY.coefficients.obj k) ≫
    (projectionInverseImageIso Rcoeff MY.genericInclusion (fη ≫ MY.genericInclusion) fη rfl).inv.app
      (MY.coefficients.obj k) ≫
    (I fη).map (MY.genericComparison.app k).hom ≫
    (cmHarrisScaledArithmeticGaloisCoefficientDiagram D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid).map
        (cmScaledGaloisArrow D ℓ ρ f (𝟙 k) 1) ≫ (MX.genericComparison.app k).inv
  have hExist := (inverseImage_map_bijective_of_smoothTrait (levelOver X.level).hom
    MX.model.hom MX.genericInclusion pGeneric (MX.finiteLocallyConstant k)).surjective c
  refine (show (I MX.genericInclusion).map hExist.choose = c from hExist.choose_spec).trans ?_
  simp [c, cmHarrisTransporterGenericSourceIso, cmHarrisArithmeticTransporterNatTrans_app, Category.assoc]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
