import Langlands.Shimura.PEL.HarrisTaylorCMTangentMarked

/-! # Coefficient change of marked Harris CM first-order lifts -/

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
local notation "orderMap" => firstOrderTestMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderConn" => firstOrderTestConnected D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "fieldConn" => connectedSpecTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "ptPull" => pointedClassTowerPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "classesG" => cmPointedLevelGroupoidClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "classesPull" => cmPointedLevelGroupoidClassEquiv_pullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "fibreMap" => tangentFibreMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

variable (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ))

local notation "FTest" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z
local notation "OTest" => cmFirstOrderPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z
local notation "ptPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z
local notation "ptMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality κ β z

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- In the pointed category the closed point commutes with coefficient change. -/
theorem cmFirstOrderPointedPoint_comp_cmFirstOrderPointedMap {k l : ℕ}
    (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) :
    ptPoint l ≫ ptMap φ = ptPoint k := by
  apply ObjectProperty.hom_ext
  apply StructuredArrow.hom_ext
  exact congrArg (fun r : fieldConn κ β ⟶ orderConn κ β k => r.hom)
    (firstOrderTestConnectedPoint_comp_firstOrderTestConnectedMap D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality κ β φ)

variable (U : SmallCMLevel D)

local notation "e₀" => cmFieldClassPointedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor κ β z U
local notation "e₁" => cmFirstOrderClassPointedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor κ β z U
set_option quotPrecheck false in
local notation "reduceG" k => pullG (ptPoint k) U.obj
set_option quotPrecheck false in
local notation "changeG" φ => pullG (ptMap φ) U.obj
local notation "eMarked" => tangentFibreMarkedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor κ β z U

/-- The pullback of a marked representative along a coefficient map can be marked
over the same residue representative. -/
theorem cmFirstOrderMarked_pullback_nonempty
    {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (X : G FTest U.obj) (Y : Marked (reduceG k) X) :
    Nonempty ((reduceG l).obj ((changeG φ).obj Y.1) ≅ X) := by
  let q : Quotient (isIsomorphicSetoid (G (OTest k) U.obj)) := Quotient.mk _ Y.1
  have hr : isomorphismClasses.map (reduceG k).toCatHom q = Quotient.mk _ X :=
    Quotient.sound ⟨Y.2⟩
  have hc := pointedClassTowerPullback_comp D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor (ptMap φ) (ptPoint l)
  rw [cmFirstOrderPointedPoint_comp_cmFirstOrderPointedMap D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality κ β z φ] at hc
  refine Quotient.exact (s := isIsomorphicSetoid (G FTest U.obj))
    (a := (reduceG l).obj ((changeG φ).obj Y.1)) (b := X) ?_
  apply (classesG FTest U.obj).injective
  change classesG FTest U.obj (isomorphismClasses.map (reduceG l).toCatHom
    (isomorphismClasses.map (changeG φ).toCatHom q)) =
      classesG FTest U.obj (Quotient.mk _ X)
  rw [classesPull (ptPoint l) U.obj, classesPull (ptMap φ) U.obj]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hc U.obj)
    (classesG (OTest k) U.obj q)).trans ?_
  exact (classesPull (ptPoint k) U.obj q).symm.trans (congrArg (classesG FTest U.obj) hr)

/-- Forgetting a marking uses the class of its underlying lift in the pointed tower. -/
theorem tangentFibreMarkedEquiv_symm_val
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) (X : G FTest U.obj)
    (hX : classesG FTest U.obj (Quotient.mk _ X) = e₀ x) (k : ℕ)
    (Y : Marked (reduceG k) X) :
    ((eMarked x X hX k).symm (Quotient.mk _ Y)).val =
      (e₁ k).symm (classesG (OTest k) U.obj (Quotient.mk _ Y.1)) := rfl

local notation "eMarkedVal" => tangentFibreMarkedEquiv_symm_val D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor κ β z U

/-- On a marked representative, the actual tangent map is represented by the pulled
object with any marking over the fixed residue object. -/
theorem tangentFibreMarkedEquiv_map_mk
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) (X : G FTest U.obj)
    (hX : classesG FTest U.obj (Quotient.mk _ X) = e₀ x)
    {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (Y : Marked (reduceG k) X) (m : (reduceG l).obj ((changeG φ).obj Y.1) ≅ X) :
    eMarked x X hX l (fibreMap U κ β x φ ((eMarked x X hX k).symm (Quotient.mk _ Y))) =
      Quotient.mk _ (⟨(changeG φ).obj Y.1, m⟩ : Marked (reduceG l) X) := by
  apply ((eMarked x X hX l).symm).injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply (e₁ l).injective
  change e₁ l (((moduli).obj U).map (orderMap κ β φ).op
      ((eMarked x X hX k).symm (Quotient.mk _ Y)).val) =
    e₁ l ((eMarked x X hX l).symm
      (Quotient.mk _ (⟨(changeG φ).obj Y.1, m⟩ : Marked (reduceG l) X))).val
  rw [eMarkedVal x X hX k Y, eMarkedVal x X hX l,
    cmFirstOrderClassPointedEquiv_map D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor κ β z U φ, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (classesPull (ptMap φ) U.obj (Quotient.mk _ Y.1)).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
