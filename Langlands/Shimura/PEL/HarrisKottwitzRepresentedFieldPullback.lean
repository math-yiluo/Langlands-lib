import Langlands.Shimura.PEL.HarrisKottwitzFieldFramePullback
import Langlands.Shimura.PEL.HarrisTaylorCMTangentConnected

/-! # Represented Harris points through a connected admissible base -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option hygiene false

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
local notation "componentwise" => ComponentwiseAdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "connectedIso" => disconnectedClassTowerConnectedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "dispull" => disconnectedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "evaluate" => unpointedClassTowerEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "duals" => unpointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "schemes" => representedCMSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
private def asComponentwise (X : Bases) (hX : componentwise X.obj) : DisBases := ⟨X.obj, hX⟩
local notation "asDis" => asComponentwise D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

private def spectrumComponent (X : Scheme.{0}) [Nonempty X] : _root_.ConnectedComponents X :=
  .mk (Classical.arbitrary X)

/-- The unpointed polarized class of a map on a connected admissible base. -/
def representedCMConnectedClass (U : SmallCMLevel D) {X : Bases}
    (hX : componentwise X.obj) (g : asDis X hX ⟶ (R U).base) :
    (unpointedClassTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor X).obj U.obj :=
  (connectedIso (asDis X hX) X.property (spectrumComponent X.obj.left)).hom.app U.obj
    ((R U).represents.hom.app (Opposite.op (asDis X hX)) (ULift.up g))

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (CommRingCat.of Ω) ⟶ Spec (.of F))

local notation "fieldTest" => cmGeometricTestBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality existence geometry p
local notation "hp" => admissibleCMFieldBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality existence geometry p
local notation "fieldConnected" => (⟨Over.mk p, hp⟩ : Bases)
local notation "pointEquiv" => representedCMFieldPointEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor existence geometry p R
local notation "repClass" => representedCMConnectedClass D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor R
local notation "point" => (⟨Ω, 𝟙 _⟩ : HarrisGeometricPoint (Spec (CommRingCat.of Ω)))

variable (U : SmallCMLevel D) {X : Bases} (hX : componentwise X.obj)
  (g : asDis X hX ⟶ (R U).base)
  (b : Spec (CommRingCat.of Ω) ⟶ X.obj.left) (hb : b ≫ X.obj.hom = p)

local notation "f" => (ObjectProperty.homMk (Over.homMk b hb) : fieldConnected ⟶ X)
local notation "k" => (ObjectProperty.homMk (Over.homMk b hb) : fieldTest ⟶ asDis X hX)
local notation "sourceEval" => evaluate X ((point).comp b)

private def factorFieldPoint :
    {x : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj U // x ≫ (R U).base.obj.hom = p} :=
  ⟨b ≫ g.hom.left, by
    change (b ≫ g.hom.left) ≫ (R U).base.obj.hom = p
    rw [Category.assoc, Over.w g.hom]
    exact hb⟩

local notation "compositePoint" => factorFieldPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R p U hX g b hb

/-- The class of a represented point factoring through a connected base is the
evaluation at the identity of the pulled unpointed class. -/
theorem representedCMFieldPointEquiv_eq_connectedPullback :
    pointEquiv U compositePoint =
      (pull f ≫ (evaluate fieldConnected point).hom).app U.obj (repClass U hX g) := by
  let Y := fieldTest
  let c : _root_.ConnectedComponents (Spec (CommRingCat.of Ω)) :=
    .mk (Classical.arbitrary _)
  let iX := connectedIso (asDis X hX) X.property (spectrumComponent X.obj.left)
  let iY := connectedIso Y hp c
  let ev := evaluate fieldConnected point
  let u := (R U).represents.hom.app (Opposite.op (asDis X hX)) (ULift.up g)
  have hrep := ConcreteCategory.congr_hom ((R U).represents.hom.naturality (k).op)
    (ULift.up g : ULift.{1} (asDis X hX ⟶ (R U).base))
  change (R U).represents.hom.app (Opposite.op Y) (ULift.up (k ≫ g)) =
    (dispull k).app U.obj u at hrep
  have hconn : dispull k ≫ iY.hom = iX.hom ≫ pull f :=
    disconnectedClassTowerConnectedIso_naturality D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor X.property hp k c
      (spectrumComponent X.obj.left)
  change (iY.hom ≫ ev.hom).app U.obj
      ((R U).represents.hom.app (Opposite.op Y) (ULift.up (k ≫ g))) = _
  rw [hrep]
  have e := congrArg (fun m => m ≫ ev.hom) hconn
  rw [Category.assoc, Category.assoc] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e U.obj) u

local notation "s" => ((point).comp b).hom
local notation "hs" => ((point).comp b).finiteFibers
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "sourceReflex" => D.harrisTaylorReflexStructure C X.obj.hom
local notation "targetReflex" => D.harrisTaylorReflexStructure C p
local notation "DataX" => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h s hs htor X.property.torsionUnits
local notation "Good" => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "Num" => HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality L
local notation "mkX" => HarrisNumericalWeilLevel.classOf D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  sourceReflex compatibility h s hs htor X.property.torsionUnits X.property.pairAdditivity L X.obj.hom
local notation "FrameX" P:max => Tate.WeilAdelicFrame preservation composition unitCoherence
  associativity comparison symmetry stability (P).hasDual (P).geometry (P).inversePoincare
  (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "rightX" P:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "pullFrame" => cmFieldPulledFrame D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h b
local notation "fieldClass" => cmFieldFrameClass D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h

/-- A frame representing the evaluated class on a connected base gives a frame
for the represented field point by actual Tate base change. -/
theorem representedCMFieldPointEquiv_eq_pulledFrame
    (x : DataX U.obj) (hx : Good sourceReflex x.1) (hn : Num X.obj.hom x.1)
    (hclass : (sourceEval).hom.app U.obj (repClass U hX g) = mkX x hx hn) :
    letI := auxiliaryStarRing D C
    letI := rightX x.1
    ∀ eta : FrameX x.1, RightOrbit.mk ((hodgeLevelFunctor D C).obj U.obj).toSubgroup eta = x.2.val →
      let lifted := pullFrame x.1 (duals f x.1) eta
      ∃ (hy : Good targetReflex lifted.1) (hny : Num p lifted.1),
        pointEquiv U compositePoint =
          fieldClass lifted.1 htor existence geometry p hy hny lifted.2 U.obj := by
  let := auxiliaryStarRing D C
  let := rightX x.1
  intro eta heta
  rw [representedCMFieldPointEquiv_eq_connectedPullback, unpointedClassTowerPullback_evaluation]
  have e := classTowerBaseChangeAlong_field_frame D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry X.obj.hom p b hb
    X.property.lieNaturality X.property.torsionUnits (duals f) X.property.pairAdditivity
    x hx hn eta heta
  obtain ⟨hy, hny, he⟩ := e
  let : QuasiSeparatedSpace (fieldConnected).obj.left := (hp).quasiSeparated
  let : ConnectedSpace (fieldConnected).obj.left := (hp).connected
  let : IsLocallyNoetherian (fieldConnected).obj.left := (hp).locallyNoetherian
  let : ∀ i : GroupScheme.Tate.Index (fun _ => True),
      IsFinite (mu (fieldConnected).obj.left i.val).X.hom := (hp).muFinite
  let : ∀ i : GroupScheme.Tate.Index (fun _ => True),
      Etale (mu (fieldConnected).obj.left i.val).X.hom := (hp).muEtale
  let m := geometricFamilyPointPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor (f).hom.left X.obj.hom (fieldConnected).obj.hom
    (Over.w (f).hom) X.property.lieNaturality X.property.torsionUnits (hp).torsionUnits
    (duals f) X.property.pairAdditivity (hp).pairAdditivity point
  exact ⟨hy, hny, (congrArg (fun w => m.app U.obj w) hclass).trans he⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
