import Langlands.Shimura.PEL.HarrisKottwitzRepresentedFieldPullback

/-! # Maps to a Harris level from a pointed connected base -/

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
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "asDis" X:max hX:max => (⟨(X).obj, hX⟩ : DisBases)
local notation "chosenComponent" X:max =>
  _root_.ConnectedComponents.mk (Classical.arbitrary (X).obj.left)
local notation "compare" X:max hX:max =>
  connectedIso (asDis X hX) (X).property (chosenComponent X)
local notation "pointed" X:max t:max => geometricClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (X).obj.hom compatibility h htor (X).property.torsionUnits (X).property.pairAdditivity t

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

/-- A map from a pointed connected admissible base to a represented Harris level
is equivalent to a normalized polarized class at the chosen geometric point. -/
def representedCMPointedHomEquiv (U : SmallCMLevel D) {X : Bases}
    (hX : componentwise X.obj) (t : HarrisGeometricPoint X.obj.left) :
    (asDis X hX ⟶ (R U).base) ≃ (pointed X t).obj U.obj :=
  Equiv.ulift.symm.trans (((R U).represents.app (Opposite.op (asDis X hX))).toEquiv.trans
    ((((compare X hX) ≪≫ evaluate X t).app U.obj).toEquiv))

local notation "pointedEquiv" => representedCMPointedHomEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor R

/-- The pointed equivalence evaluates the connected polarized class. -/
theorem representedCMPointedHomEquiv_apply (U : SmallCMLevel D) {X : Bases}
    (hX : componentwise X.obj) (t : HarrisGeometricPoint X.obj.left)
    (g : asDis X hX ⟶ (R U).base) :
    pointedEquiv U hX t g = (evaluate X t).hom.app U.obj
      (representedCMConnectedClass D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor R U hX g) := rfl

/-- A level map on represented morphisms gives the original transporter on
pointed classes. -/
theorem representedCMPointedHomEquiv_map {U V : SmallCMLevel D} (k : U ⟶ V)
    {X : Bases} (hX : componentwise X.obj) (t : HarrisGeometricPoint X.obj.left)
    (g : asDis X hX ⟶ (R U).base) :
    pointedEquiv V hX t (g ≫ (baseTower R).map k) =
      (pointed X t).map k.hom (pointedEquiv U hX t g) := by
  let e := (compare X hX) ≪≫ evaluate X t
  let u := (R U).represents.hom.app (Opposite.op (asDis X hX)) (ULift.up g)
  change e.hom.app V.obj ((R V).represents.hom.app (Opposite.op (asDis X hX))
    (ULift.up (g ≫ (baseTower R).map k))) = (pointed X t).map k.hom (e.hom.app U.obj u)
  rw [representedCMBaseTower_map_classes]
  exact e.hom.naturality_apply k.hom u

local notation "pointPull" X:max Y:max f:max t:max => geometricFamilyPointPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor (f).hom.left
  (X).obj.hom (Y).obj.hom (Over.w (f).hom) (X).property.lieNaturality
  (X).property.torsionUnits (Y).property.torsionUnits (duals f)
  (X).property.pairAdditivity (Y).property.pairAdditivity t

/-- Precomposition by a morphism of connected admissible bases is computed by
actual pointed pullback. -/
theorem representedCMPointedHomEquiv_comp (U : SmallCMLevel D) {X Y : Bases}
    (hX : componentwise X.obj) (hY : componentwise Y.obj) (f : Y ⟶ X)
    (t : HarrisGeometricPoint Y.obj.left) (g : asDis X hX ⟶ (R U).base) :
    pointedEquiv U hY t ((ObjectProperty.homMk f.hom : asDis Y hY ⟶ asDis X hX) ≫ g) =
      (pointPull X Y f t).app U.obj (pointedEquiv U hX (t.comp f.hom.left) g) := by
  let k : asDis Y hY ⟶ asDis X hX := ObjectProperty.homMk f.hom
  let u := (R U).represents.hom.app (Opposite.op (asDis X hX)) (ULift.up g)
  have hrep := ConcreteCategory.congr_hom ((R U).represents.hom.naturality k.op)
    (ULift.up g : ULift.{1} (asDis X hX ⟶ (R U).base))
  change (R U).represents.hom.app (Opposite.op (asDis Y hY)) (ULift.up (k ≫ g)) =
    (dispull k).app U.obj u at hrep
  have hconn : dispull k ≫ (compare Y hY).hom = (compare X hX).hom ≫ pull f :=
    disconnectedClassTowerConnectedIso_naturality D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor X.property Y.property k
      (chosenComponent Y) (chosenComponent X)
  have htotal : dispull k ≫ ((compare Y hY) ≪≫ evaluate Y t).hom =
      ((compare X hX) ≪≫ evaluate X (t.comp f.hom.left)).hom ≫ pointPull X Y f t := by
    change dispull k ≫ (compare Y hY).hom ≫ (evaluate Y t).hom =
      ((compare X hX).hom ≫ (evaluate X (t.comp f.hom.left)).hom) ≫ pointPull X Y f t
    rw [← Category.assoc (dispull k), hconn, Category.assoc,
      unpointedClassTowerPullback_evaluation, Category.assoc]
  change ((compare Y hY) ≪≫ evaluate Y t).hom.app U.obj
      ((R U).represents.hom.app (Opposite.op (asDis Y hY)) (ULift.up (k ≫ g))) = _
  rw [hrep]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app htotal U.obj) u

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
