import Langlands.Shimura.PEL.HarrisTaylorCMTangentDimensionStatement
import Langlands.Shimura.PEL.HarrisTaylorCMDvrPointedReduction

/-! # Connected presentation of the Harris CM first-order fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.AlgebraicGeometry.FirstOrderLifts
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
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "admissible" => AdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "connectedIso" => disconnectedClassTowerConnectedIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "inclusionIso" => componentCMBaseInclusionIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "componentHom" => componentCMBaseHomTo D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "tower" => unpointedClassTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pullComp" => unpointedClassTowerPullback_comp D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "disPull" => disconnectedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

/-- The connected comparison commutes with pullback for any choices of component indices. -/
theorem disconnectedClassTowerConnectedIso_naturality
    {X Y : DisBases} (hX : admissible X.obj) (hY : admissible Y.obj) (f : Y ⟶ X)
    (c : _root_.ConnectedComponents Y.obj.left) (d : _root_.ConnectedComponents X.obj.left) :
    disPull f ≫ (connectedIso Y hY c).hom =
      (connectedIso X hX d).hom ≫
        pull (ObjectProperty.homMk f.hom : (⟨Y.obj, hY⟩ : Bases) ⟶ (⟨X.obj, hX⟩ : Bases)) := by
  let : ConnectedSpace X.obj.left := hX.connected
  let : ConnectedSpace Y.obj.left := hY.connected
  let g : (⟨Y.obj, hY⟩ : Bases) ⟶ (⟨X.obj, hX⟩ : Bases) := ObjectProperty.homMk f.hom
  let hd : componentMap f.hom.left c = d := Subsingleton.elim _ _
  let k := componentHom f c d hd
  let iX := inclusionIso X hX d
  let iY := inclusionIso Y hY c
  have commutes : k ≫ iX.hom = iY.hom ≫ g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    change componentHomTo f.hom.left c d hd ≫ (componentInclusionIso X.obj.left d).hom =
      (componentInclusionIso Y.obj.left c).hom ≫ f.hom.left
    rw [componentInclusionIso_hom, componentInclusionIso_hom, componentHomTo_ι]
  have invCommutes : iY.inv ≫ k = g ≫ iX.inv := by
    calc
      iY.inv ≫ k = (iY.inv ≫ (k ≫ iX.hom)) ≫ iX.inv := by simp
      _ = g ≫ iX.inv := by rw [commutes]; simp
  have pullCommutes : pull k ≫ pull iY.inv = pull iX.inv ≫ pull g :=
    (pullComp k iY.inv).trans ((congrArg (fun r => pull r) invCommutes).trans
      (pullComp iX.inv g).symm)
  ext U v
  change (pull iY.inv).app U ((disPull f).app U v c) =
    (pull g).app U ((pull iX.inv).app U (v d))
  rw [disconnectedClassTowerPullback_app_eq D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f U v c d hd]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app pullCommutes U) (v d)

local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality
local notation "orderTest" => firstOrderTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderPoint" => firstOrderTestPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderMap" => firstOrderTestMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "fieldTest" => connectedSpecTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "fibre" => tangentFibre D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "fibreMap" => tangentFibreMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

/-- The split first-order test with its connected admissibility structure. -/
def firstOrderTestConnected (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (k : ℕ) : Bases := by
  refine ⟨(orderTest κ β k).obj, ?_⟩
  let : ConnectedSpace (orderTest κ β k).obj.left := by
    let b := Spec.map (fstMap κ k)
    have hc : _root_.IsConnected (Set.range b) := isConnected_range b.continuous
    rw [range_specMap_fstMap κ k] at hc
    exact connectedSpace_iff_univ.mpr hc
  let : IsLocallyNoetherian (orderTest κ β k).obj.left :=
    (orderTest κ β k).property.locallyNoetherian
  exact (admissibleCMBase_iff_dualGeometry D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (orderTest κ β k).obj).mpr
      (fun B => ⟨relativeDualSchemeExistence _ B, relativeDualSchemeGeometry _ B _⟩)

local notation "orderConn" => firstOrderTestConnected D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality

/-- The closed point of the split test in the connected category. -/
def firstOrderTestConnectedPoint (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (k : ℕ) : fieldTest κ β ⟶ orderConn κ β k :=
  ObjectProperty.homMk (orderPoint κ β k).hom

/-- The test morphism for a linear coefficient map in the connected category. -/
def firstOrderTestConnectedMap (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    orderConn κ β l ⟶ orderConn κ β k :=
  ObjectProperty.homMk (orderMap κ β φ).hom

local notation "connPoint" => firstOrderTestConnectedPoint D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "connMap" => firstOrderTestConnectedMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality

omit [IsCMField F] [IsScalarTower ℚ F A] in
theorem firstOrderTestConnectedPoint_comp_firstOrderTestConnectedMap
    (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    connPoint κ β l ≫ connMap κ β φ = connPoint κ β k := by
  apply ObjectProperty.hom_ext
  exact congrArg (fun f : test κ β ⟶ orderTest κ β k => f.hom)
    (firstOrderTestPoint_comp_firstOrderTestMap D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality κ β φ)

section Fibres

variable (U : SmallCMLevel D) (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))

local notation "c₀" => _root_.ConnectedComponents.mk (IsLocalRing.closedPoint κ)
local notation "c₁" k => _root_.ConnectedComponents.mk
  ((Spec.map (fstMap κ k)) (IsLocalRing.closedPoint κ))

/-- Compare the two class presentations over the residue field. -/
def cmFieldClassConnectedEquiv :
    ((moduli).obj U).obj (Opposite.op (test κ β)) ≃ (tower (fieldTest κ β)).obj U.obj :=
  ((connectedIso (test κ β) (fieldTest κ β).property c₀).app U.obj).toEquiv

/-- Compare the two class presentations over a split first-order test. -/
def firstOrderClassConnectedEquiv (k : ℕ) :
    ((moduli).obj U).obj (Opposite.op (orderTest κ β k)) ≃ (tower (orderConn κ β k)).obj U.obj :=
  ((connectedIso (orderTest κ β k) (orderConn κ β k).property (c₁ k)).app U.obj).toEquiv

local notation "e₀" => cmFieldClassConnectedEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor U κ β
local notation "e₁" => firstOrderClassConnectedEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor U κ β

theorem firstOrderClassConnectedEquiv_point (k : ℕ)
    (y : ((moduli).obj U).obj (Opposite.op (orderTest κ β k))) :
    e₀ (((moduli).obj U).map (orderPoint κ β k).op y) =
      (pull (connPoint κ β k)).app U.obj (e₁ k y) := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (disconnectedClassTowerConnectedIso_naturality D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor
      (orderConn κ β k).property (fieldTest κ β).property (orderPoint κ β k) c₀ (c₁ k))
    U.obj) y

theorem firstOrderClassConnectedEquiv_map {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (y : ((moduli).obj U).obj (Opposite.op (orderTest κ β k))) :
    e₁ l (((moduli).obj U).map (orderMap κ β φ).op y) =
      (pull (connMap κ β φ)).app U.obj (e₁ k y) := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (disconnectedClassTowerConnectedIso_naturality D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor
      (orderConn κ β k).property (orderConn κ β l).property (orderMap κ β φ) (c₁ l) (c₁ k))
    U.obj) y

/-- The published tangent fibre in the connected presentation. -/
def tangentFibreConnectedEquiv (x : ((moduli).obj U).obj (Opposite.op (test κ β))) (k : ℕ) :
    fibre U κ β x k ≃
      {y : (tower (orderConn κ β k)).obj U.obj //
        (pull (connPoint κ β k)).app U.obj y = e₀ x} :=
  Equiv.subtypeEquiv (e₁ k) (fun y => by
    change ((moduli).obj U).map (orderPoint κ β k).op y = x ↔
      (pull (connPoint κ β k)).app U.obj (e₁ k y) = e₀ x
    rw [← firstOrderClassConnectedEquiv_point D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor U κ β k y]
    exact ⟨congrArg e₀, fun hy => Equiv.injective e₀ hy⟩)

local notation "fibreEquiv" => tangentFibreConnectedEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor U κ β

/-- In the connected presentation the tangent map is ordinary class pullback. -/
theorem tangentFibreConnectedEquiv_natural
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (y : fibre U κ β x k) :
    (fibreEquiv x l (fibreMap U κ β x φ y)).val =
      (pull (connMap κ β φ)).app U.obj (fibreEquiv x k y).val :=
  firstOrderClassConnectedEquiv_map D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor U κ β φ y.val

end Fibres

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
