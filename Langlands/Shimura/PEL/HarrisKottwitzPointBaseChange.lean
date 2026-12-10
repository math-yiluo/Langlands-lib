import Langlands.Shimura.PEL.HarrisKottwitzPointRepresentability
import Langlands.Shimura.PEL.HarrisTaylorCMTangentConnected

/-! # Base change of represented Harris CM points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry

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

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "connectedIso" => disconnectedClassTowerConnectedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "dispull" => disconnectedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})

private def connectedFieldBase {Ω : Type} [Field Ω]
    (p : Spec (CommRingCat.of Ω) ⟶ Spec (.of F)) : Bases :=
  ⟨Over.mk p, admissibleCMFieldBase D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality existence geometry p⟩

local notation "connected" => connectedFieldBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality existence geometry
local notation "fieldTest" => cmGeometricTestBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality existence geometry
local notation "pointClasses" => cmFieldPointClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor existence geometry
local notation "evaluate" => unpointedClassTowerEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "move" => geometricClassComparison D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "pullAt" => geometricFamilyPointPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "duals" => unpointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
  (p : Spec (CommRingCat.of Ω) ⟶ Spec (.of F))
  (q : Spec (CommRingCat.of Ω') ⟶ Spec (.of F))
  (b : Spec (CommRingCat.of Ω') ⟶ Spec (CommRingCat.of Ω)) (hb : b ≫ p = q)

/-- Pullback of identity-point classes along a morphism of algebraically closed
field spectra over the CM field. Compare the source identity with the pushed
target identity, then use pointed polarized pullback. -/
def cmFieldPointClassPullback : pointClasses p ⟶ pointClasses q := by
  let X := connected p
  let Y := connected q
  let f : Y ⟶ X := ObjectProperty.homMk (Over.homMk b hb)
  let a : HarrisGeometricPoint X.obj.left := ⟨Ω, 𝟙 _⟩
  let a' : HarrisGeometricPoint Y.obj.left := ⟨Ω', 𝟙 _⟩
  exact (move X.obj.hom compatibility h htor X.property.torsionUnits X.property.pairAdditivity
    a (a'.comp f.hom.left)).hom ≫
    pullAt f.hom.left X.obj.hom Y.obj.hom (Over.w f.hom) X.property.lieNaturality
      X.property.torsionUnits Y.property.torsionUnits (duals f)
      X.property.pairAdditivity Y.property.pairAdditivity a'

local notation "pointPull" => cmFieldPointClassPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor existence geometry
local notation "schemes" => representedCMSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pointEquiv" => representedCMFieldPointEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor existence geometry

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

/-- Precomposing a represented point by a morphism of field spectra corresponds
to actual pullback of its normalized polarized class. -/
theorem representedCMFieldPointEquiv_baseChange (U : SmallCMLevel D)
    (x : {x : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj U // x ≫ (R U).base.obj.hom = p}) :
    pointEquiv q R U ⟨b ≫ x.val, by rw [Category.assoc, x.property, hb]⟩ =
      (pointPull p q b hb).app U.obj (pointEquiv p R U x) := by
  let X := fieldTest p
  let Y := fieldTest q
  let Xc := connected p
  let Yc := connected q
  let cX : _root_.ConnectedComponents (Spec (CommRingCat.of Ω)) := .mk (Classical.arbitrary _)
  let cY : _root_.ConnectedComponents (Spec (CommRingCat.of Ω')) := .mk (Classical.arbitrary _)
  let iX := connectedIso X Xc.property cX
  let iY := connectedIso Y Yc.property cY
  let a : HarrisGeometricPoint Xc.obj.left := ⟨Ω, 𝟙 _⟩
  let a' : HarrisGeometricPoint Yc.obj.left := ⟨Ω', 𝟙 _⟩
  let k : Y ⟶ X := ObjectProperty.homMk (Over.homMk b hb)
  let f : Yc ⟶ Xc := ObjectProperty.homMk k.hom
  let z : X ⟶ (R U).base := ObjectProperty.homMk (Over.homMk x.val x.property)
  let u := (R U).represents.hom.app (Opposite.op X) (ULift.up z)
  have hrep := ConcreteCategory.congr_hom ((R U).represents.hom.naturality k.op)
    (ULift.up z : ULift.{1} (X ⟶ (R U).base))
  change (R U).represents.hom.app (Opposite.op Y) (ULift.up (k ≫ z)) =
    (dispull k).app U.obj u at hrep
  have hconn : dispull k ≫ iY.hom = iX.hom ≫ pull f :=
    disconnectedClassTowerConnectedIso_naturality D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor Xc.property Yc.property k cY cX
  let m := (move Xc.obj.hom compatibility h htor Xc.property.torsionUnits
    Xc.property.pairAdditivity a (a'.comp f.hom.left)).hom
  have hmove : (evaluate Xc a).hom ≫ m = (evaluate Xc (a'.comp f.hom.left)).hom :=
    congrArg Iso.hom (geometricFamilyEvaluationIso_comparison D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality Xc.obj.hom
      compatibility h htor Xc.property.torsionUnits Xc.property.pairAdditivity
      a (a'.comp f.hom.left))
  have hcompare : dispull k ≫ iY.hom ≫ (evaluate Yc a').hom =
      iX.hom ≫ (evaluate Xc a).hom ≫ pointPull p q b hb := by
    rw [← Category.assoc (dispull k), hconn, Category.assoc iX.hom,
      unpointedClassTowerPullback_evaluation]
    change iX.hom ≫ (evaluate Xc (a'.comp f.hom.left)).hom ≫ _ =
      iX.hom ≫ (evaluate Xc a).hom ≫ m ≫ _
    rw [← hmove, Category.assoc]
    rfl
  change (iY.hom ≫ (evaluate Yc a').hom).app U.obj
      ((R U).represents.hom.app (Opposite.op Y) (ULift.up (k ≫ z))) =
    (iX.hom ≫ (evaluate Xc a).hom ≫ pointPull p q b hb).app U.obj u
  rw [hrep]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompare U.obj) u

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
