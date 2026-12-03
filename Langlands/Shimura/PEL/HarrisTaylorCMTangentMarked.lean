import Langlands.Shimura.PEL.HarrisTaylorCMTangentConnected
import Langlands.Shimura.PEL.HarrisTaylorCMTangentFormsStatement
import Langlands.Shimura.PEL.HarrisTaylorCMPointedLevelGroupoid

/-! # Marked lifts in the Harris CM first-order fibres -/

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
open Langlands.CategoryTheory.RigidMarkedFibre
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

local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality
local notation "orderTest" => firstOrderTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderPoint" => firstOrderTestPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderMap" => firstOrderTestMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "fieldConn" => connectedSpecTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderConn" => firstOrderTestConnected D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "connPoint" => firstOrderTestConnectedPoint D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "connMap" => firstOrderTestConnectedMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "ptBase" => cmPointedBaseOfConnected D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "ptHom" => cmPointedBaseHomOfConnected D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "ptTower" => pointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "ptPull" => pointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "eval" => cmPointedEvaluationIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "evalPull" => cmPointedEvaluationIso_pullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "classesG" => cmPointedLevelGroupoidClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "fibre" => tangentFibre D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor
local notation "fibreMap" => tangentFibreMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

variable (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ))

local notation "s₀" => 𝟙 (Spec (CommRingCat.of Ω)) ≫ z
set_option quotPrecheck false in
local notation "s₁" k => (s₀) ≫ (connPoint κ β k).hom.left
local notation "Pointed" => AdmissiblePointedBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality (Ω := Ω)

/-- The residue field with its chosen geometric point. -/
def cmFieldPointedTest : Pointed := ptBase (fieldConn κ β) (s₀)

/-- The first-order test pointed through its closed point. -/
def cmFirstOrderPointedTest (k : ℕ) : Pointed := ptBase (orderConn κ β k) (s₁ k)

local notation "FTest" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z
local notation "OTest" => cmFirstOrderPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z

/-- The closed point of the first-order test as a pointed morphism. -/
def cmFirstOrderPointedPoint (k : ℕ) : FTest ⟶ OTest k :=
  ptHom (connPoint κ β k) (s₁ k) (s₀) rfl

/-- A coefficient map preserves the geometric pointing through the closed point. -/
def cmFirstOrderPointedMap {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    OTest l ⟶ OTest k := by
  refine ptHom (connMap κ β φ) (s₁ k) (s₁ l) ?_
  rw [Category.assoc]
  exact congrArg (fun r : fieldConn κ β ⟶ orderConn κ β k => (s₀) ≫ r.hom.left)
    (firstOrderTestConnectedPoint_comp_firstOrderTestConnectedMap D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality κ β φ)

local notation "ptPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z
local notation "ptMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z

variable (U : SmallCMLevel D)

local notation "fieldE" => cmFieldClassConnectedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor U κ β
local notation "orderE" => firstOrderClassConnectedEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor U κ β

/-- Evaluate the actual residue classes in their pointed presentation. -/
def cmFieldClassPointedEquiv :
    ((moduli).obj U).obj (Opposite.op (test κ β)) ≃ (ptTower FTest).obj U.obj :=
  (fieldE).trans (((eval (fieldConn κ β) (s₀)).app U.obj).toEquiv)

/-- Evaluate the actual first-order classes in their pointed presentation. -/
def cmFirstOrderClassPointedEquiv (k : ℕ) :
    ((moduli).obj U).obj (Opposite.op (orderTest κ β k)) ≃ (ptTower (OTest k)).obj U.obj :=
  (orderE k).trans (((eval (orderConn κ β k) (s₁ k)).app U.obj).toEquiv)

local notation "e₀" => cmFieldClassPointedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor κ β z U
local notation "e₁" => cmFirstOrderClassPointedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor κ β z U

theorem cmFirstOrderClassPointedEquiv_point (k : ℕ)
    (y : ((moduli).obj U).obj (Opposite.op (orderTest κ β k))) :
    e₀ (((moduli).obj U).map (orderPoint κ β k).op y) =
      (ptPull (ptPoint k)).app U.obj (e₁ k y) := by
  change ((eval (fieldConn κ β) (s₀)).app U.obj).hom
    (fieldE (((moduli).obj U).map (orderPoint κ β k).op y)) = _
  rw [firstOrderClassConnectedEquiv_point D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U κ β k y]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (evalPull (connPoint κ β k) (s₁ k) (s₀) rfl) U.obj) (orderE k y)

theorem cmFirstOrderClassPointedEquiv_map {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (y : ((moduli).obj U).obj (Opposite.op (orderTest κ β k))) :
    e₁ l (((moduli).obj U).map (orderMap κ β φ).op y) =
      (ptPull (ptMap φ)).app U.obj (e₁ k y) := by
  let f := connMap κ β φ
  have hs : (s₁ l) ≫ f.hom.left = (s₁ k) := StructuredArrow.w (ptMap φ).hom
  change ((eval (orderConn κ β l) (s₁ l)).app U.obj).hom
    (orderE l (((moduli).obj U).map (orderMap κ β φ).op y)) = _
  rw [firstOrderClassConnectedEquiv_map D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U κ β φ y]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (evalPull f (s₁ k) (s₁ l) hs) U.obj) (orderE k y)

theorem cmFieldClassPointedEquiv_exists_rep
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) :
    ∃ X : G FTest U.obj, classesG FTest U.obj (Quotient.mk _ X) = e₀ x := by
  obtain ⟨X, hX⟩ := Quotient.exists_rep ((classesG FTest U.obj).symm (e₀ x))
  exact ⟨X, (congrArg (classesG FTest U.obj) hX).trans (Equiv.apply_symm_apply _ _)⟩

/-- The residue object obeys the actual normalized determinant and dimension conditions. -/
theorem cmFieldPointedRepresentative_condition (X : G FTest U.obj) :
    letI := auxiliaryStarRing D C
    D.HarrisTaylorCMDeterminantDimensionCondition C β
      X.obj.representative.1.actionObj.abelianScheme X.obj.representative.1.actionObj.action := by
  let := auxiliaryStarRing D C
  exact (determinantDimensionCondition_iff D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality β X.obj.representative.1).mpr X.property

/-- A representative of the pointed residue class gives the same normalized action
class as the published forgetful map on unpointed residue classes. -/
theorem cmFieldPointedRepresentative_actionClass
    (x : ((moduli).obj U).obj (Opposite.op (test κ β)))
    (X : G FTest U.obj) (hX : classesG FTest U.obj (Quotient.mk _ X) = e₀ x) :
    letI := auxiliaryStarRing D C
    D.harrisTaylorCMActionClassOf C β X.obj.representative.1.actionObj
      (cmFieldPointedRepresentative_condition D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality compatibility h htor κ β z U X) =
    cmFieldModuliActionClass D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor U κ β x := by
  let := auxiliaryStarRing D C
  let a : HarrisGeometricPoint (fieldConn κ β).obj.left := { Ω := Ω, hom := s₀ }
  let forget := unpointedForgetCMAction D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (fun Y => (lieBaseChangeNaturalityStatements Y).1) (fieldConn κ β)
  let forgetAt := geometricClassTowerForgetCMAction D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality compatibility h htor
    (fieldConn κ β) a
  change _ = forget.app U.obj (fieldE x)
  rw [unpointedForgetCMAction_app D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (fun Y => (lieBaseChangeNaturalityStatements Y).1) (fieldConn κ β) a U.obj (fieldE x)]
  change _ = forgetAt.app U.obj (e₀ x)
  rw [← hX]
  rfl

local notation "reduceG" k => pullG (ptPoint k) U.obj

/-- The actual tangent fibre is the marked quotient over a chosen normalized residue
representative at sufficiently small level. -/
def tangentFibreMarkedEquiv
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) (X : G FTest U.obj)
    (hX : classesG FTest U.obj (Quotient.mk _ X) = e₀ x) (k : ℕ) :
    fibre U κ β x k ≃ MarkedClasses (reduceG k) X := by
  letI : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (.of κ)) k.val).X.hom :=
    (fieldConn κ β).property.muFinite
  letI : ∀ k : Index (fun _ => True), Etale (mu (Spec (.of κ)) k.val).X.hom :=
    (fieldConn κ β).property.muEtale
  letI : Subsingleton (X ≅ X) :=
    cmLevelGroupoid_aut_subsingleton D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor β (fieldConn κ β).property.lieNaturality
      (fieldConn κ β).property.torsionUnits (fieldConn κ β).property.pairAdditivity z
      (FTest).property.finiteFibers U X
  let e := (classesG (OTest k) U.obj).trans (e₁ k).symm
  refine ((forgetEquiv (reduceG k) X).trans (Equiv.subtypeEquiv e ?_)).symm
  intro y
  change isomorphismClasses.map (reduceG k).toCatHom y = Quotient.mk _ X ↔
    ((moduli).obj U).map (orderPoint κ β k).op (e y) = x
  have heval :
      classesG FTest U.obj (isomorphismClasses.map (reduceG k).toCatHom y) =
        e₀ (((moduli).obj U).map (orderPoint κ β k).op (e y)) := by
    rw [cmPointedLevelGroupoidClassEquiv_pullback D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor (ptPoint k) U.obj y,
      cmFirstOrderClassPointedEquiv_point D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor κ β z U k (e y)]
    change (ptPull (ptPoint k)).app U.obj (classesG (OTest k) U.obj y) =
      (ptPull (ptPoint k)).app U.obj (e₁ k ((e₁ k).symm (classesG (OTest k) U.obj y)))
    rw [Equiv.apply_symm_apply]
  constructor
  · intro hy
    exact (e₀).injective (heval.symm.trans ((congrArg (classesG FTest U.obj) hy).trans hX))
  · intro hy
    exact (classesG FTest U.obj).injective (heval.trans ((congrArg e₀ hy).trans hX.symm))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
