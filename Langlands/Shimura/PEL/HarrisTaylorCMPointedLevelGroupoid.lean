import Langlands.Shimura.PEL.HarrisTaylorCMLevelGroupoidPullback
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedPointedPresheaf
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedUnpointedPresheaf

/-! # The Harris level groupoid on admissible pointed bases -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

section Alignment

variable {Ω : Type} [Field Ω] {S T : Scheme.{0}} [QuasiSeparatedSpace S] [QuasiSeparatedSpace T]
  (b : T ⟶ S) (p : S ⟶ Spec (.of F)) (q : T ⟶ Spec (.of F))
  (s : Spec (.of Ω) ⟶ S) (t : Spec (.of Ω) ⟶ T) (hp : b ≫ p = q) (hsq : t ≫ b = s)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y)) (ht : ∀ Y : Cover T, Finite (Fiber t Y))
  (lieS : LieBaseChangeNaturalityStatement S)
  (huS : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(S, ⊤)))
  (huT : ∀ k : Index (fun _ => True), IsUnit (k.val : Γ(T, ⊤)))
  [∀ k : Index (fun _ => True), IsFinite (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu S k.val).X.hom]
  [∀ k : Index (fun _ => True), IsFinite (mu T k.val).X.hom]
  [∀ k : Index (fun _ => True), Etale (mu T k.val).X.hom]
  (dualData : ∀ X : PositivePolarizedAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (S := S),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality b X)
  (addS : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := S))
  (addT : PositivePairAdditivity D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality (S := T))

local notation "groupoid" => CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "classes" => cmLevelGroupoidClassEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor

/-- Pull back a level groupoid along a morphism with specified structural and point triangles. -/
def cmLevelGroupoidPullbackAlong (U : HarrisLevel D) :
    groupoid p s hs huS addS U ⥤ groupoid q t ht huT addT U := by
  subst q s
  exact cmLevelGroupoidPullback D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    b compatibility h t ht hs htor huS huT dualData p lieS addS addT U

local notation "along" => cmLevelGroupoidPullbackAlong D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor b p q s t hp hsq hs ht lieS
  huS huT dualData addS addT
local notation "classAlong" => classTowerBaseChangeAlong D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor b p q s t hp hsq hs ht lieS
  huS huT dualData addS addT

/-- The aligned pullback functor induces the aligned pullback on normalized classes. -/
theorem cmLevelGroupoidClassEquiv_pullbackAlong (U : HarrisLevel D)
    (x : Quotient (isIsomorphicSetoid (groupoid p s hs huS addS U))) :
    classes q t ht huT addT U (isomorphismClasses.map (along U).toCatHom x) =
      (classAlong).app U (classes p s hs huS addS U x) := by
  subst q s
  exact cmLevelGroupoidClassEquiv_pullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability b compatibility h t ht hs htor huS huT dualData p lieS addS addT U x

end Alignment

section AdmissibleBases

variable {Ω : Type} [Field Ω]

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "Pointed" => AdmissiblePointedBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (Ω := Ω)
local notation "tower" => unpointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "ptTower" => pointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "ptPull" => pointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "ptDuals" => pointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "groupoid" => CMLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "classes" => cmLevelGroupoidClassEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor

/-- The normalized groupoid on an admissible pointed base. -/
abbrev CMPointedLevelGroupoid (X : Pointed) (U : HarrisLevel D) :=
  groupoid X.obj.right.hom X.obj.hom X.property.finiteFibers X.property.torsionUnits
    X.property.pairAdditivity U

local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor

/-- Transport a pointed normalized representative and its witnesses along an admissible
pointed morphism. -/
def cmPointedLevelGroupoidPullback {X Y : Pointed} (f : Y ⟶ X) (U : HarrisLevel D) :
    G X U ⥤ G Y U :=
  cmLevelGroupoidPullbackAlong D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor f.hom.right.left X.obj.right.hom Y.obj.right.hom X.obj.hom Y.obj.hom
    (Over.w f.hom.right) (StructuredArrow.w f.hom) X.property.finiteFibers Y.property.finiteFibers
    X.property.lieNaturality X.property.torsionUnits Y.property.torsionUnits (ptDuals f)
    X.property.pairAdditivity Y.property.pairAdditivity U

local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

/-- The isomorphism classes are the existing pointed class tower at the given level. -/
def cmPointedLevelGroupoidClassEquiv (X : Pointed) (U : HarrisLevel D) :
    Quotient (isIsomorphicSetoid (G X U)) ≃ (ptTower X).obj U :=
  classes X.obj.right.hom X.obj.hom X.property.finiteFibers X.property.torsionUnits
    X.property.pairAdditivity U

local notation "eClass" => cmPointedLevelGroupoidClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor

theorem cmPointedLevelGroupoidClassEquiv_pullback {X Y : Pointed} (f : Y ⟶ X)
    (U : HarrisLevel D) (x : Quotient (isIsomorphicSetoid (G X U))) :
    eClass Y U (isomorphismClasses.map (pullG f U).toCatHom x) =
      (ptPull f).app U (eClass X U x) :=
  cmLevelGroupoidClassEquiv_pullbackAlong D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor f.hom.right.left X.obj.right.hom Y.obj.right.hom X.obj.hom Y.obj.hom
    (Over.w f.hom.right) (StructuredArrow.w f.hom) X.property.finiteFibers Y.property.finiteFibers
    X.property.lieNaturality X.property.torsionUnits Y.property.torsionUnits (ptDuals f)
    X.property.pairAdditivity Y.property.pairAdditivity U x

variable [IsAlgClosed Ω]

/-- A geometric point of a connected admissible base supplies an admissible pointed base. -/
def cmPointedBaseOfConnected (X : Bases) (s : Spec (.of Ω) ⟶ X.obj.left) : Pointed :=
  ⟨StructuredArrow.mk (T := Over.forget (Spec (.of F))) (Y := X.obj) s,
    ⟨X.property.quasiSeparated, geometricFiberFinite s, X.property.torsionUnits,
      X.property.muFinite, X.property.muEtale, X.property.lieNaturality,
      X.property.pairAdditivity, X.property.dualExists⟩⟩

local notation "ptBase" => cmPointedBaseOfConnected D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality

/-- A morphism carrying the chosen geometric point to the chosen geometric point is pointed. -/
def cmPointedBaseHomOfConnected {X Y : Bases} (f : Y ⟶ X)
    (s : Spec (.of Ω) ⟶ X.obj.left) (t : Spec (.of Ω) ⟶ Y.obj.left)
    (hs : t ≫ f.hom.left = s) : ptBase Y t ⟶ ptBase X s :=
  ObjectProperty.homMk (StructuredArrow.homMk f.hom hs)

local notation "ptHom" => cmPointedBaseHomOfConnected D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

/-- Evaluation at a geometric point recovers the admissible pointed tower. -/
def cmPointedEvaluationIso (X : Bases) (s : Spec (.of Ω) ⟶ X.obj.left) :
    tower X ≅ ptTower (ptBase X s) :=
  unpointedClassTowerEvaluationIso D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor X
    { Ω := Ω, hom := s }

local notation "eval" => cmPointedEvaluationIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor

theorem cmPointedEvaluationIso_pullback {X Y : Bases} (f : Y ⟶ X)
    (s : Spec (.of Ω) ⟶ X.obj.left) (t : Spec (.of Ω) ⟶ Y.obj.left)
    (hs : t ≫ f.hom.left = s) :
    pull f ≫ (eval Y t).hom = (eval X s).hom ≫ ptPull (ptHom f s t hs) := by
  subst s
  exact unpointedClassTowerPullback_evaluation D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f { Ω := Ω, hom := t }

end AdmissibleBases

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
