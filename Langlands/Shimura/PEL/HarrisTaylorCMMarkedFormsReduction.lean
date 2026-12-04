import Langlands.Shimura.PEL.HarrisTaylorCMTangentMarkedNaturality

/-! # Reduction of the Harris tangent forms comparison to marked lifts -/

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
open Langlands.Algebra.RosatiSymmetric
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

local notation "fieldPointed" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "pointedPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "pointedMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "G" => CMPointedLevelGroupoid D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "eMarked" => tangentFibreMarkedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "fibreMap" => tangentFibreMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

/-- The geometric point of a field given by its algebraic closure. -/
abbrev cmResidueClosurePoint (κ : Type) [Field κ] :
    Spec (.of (AlgebraicClosure κ)) ⟶ Spec (.of κ) :=
  Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ)))

/-- In the split first-order tests, polarized marked lifts of a residue representative
have the expected Rosati-balanced symmetric forms as their coordinates. The map of
coordinates is specified on actual pulled representatives with their residue marking. -/
def CMMarkedTangentFormsStatement : Prop :=
  letI := auxiliaryStarRing D C
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (U : SmallCMLevel D) (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (X : G (fieldPointed κ β (cmResidueClosurePoint κ)) U.obj),
    let z := cmResidueClosurePoint κ
    let reduce := fun k => pullG (pointedPoint κ β z k) U.obj
    let ρ := cmLieCovectorAction β X.obj.representative.1.actionObj.abelianScheme
      X.obj.representative.1.actionObj.action
    ∃ e : ∀ k : ℕ, MarkedClasses (reduce k) X ≃ forms ρ (I := Fin k → κ),
      ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (Y : Marked (reduce k) X)
        (m : (reduce l).obj ((pullG (pointedMap κ β z φ) U.obj).obj Y.1) ≅ X),
        e l (Quotient.mk _ (⟨(pullG (pointedMap κ β z φ) U.obj).obj Y.1, m⟩ :
            Marked (reduce l) X)) =
          mapCoefficients ρ φ (e k (Quotient.mk _ Y))

local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality
local notation "fibre" => tangentFibre D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor
local notation "classesG" => cmPointedLevelGroupoidClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor
local notation "e₀" => cmFieldClassPointedEquiv D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

section Coordinates

variable (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ)) (U : SmallCMLevel D)

/-- Coordinates on marked classes that satisfy a coefficient formula on pulled marked
representatives are natural for the actual tangent maps. -/
theorem tangentFibreMarkedEquiv_coordinates_natural
    (x : ((moduli).obj U).obj (Opposite.op (test κ β)))
    (X : G (fieldPointed κ β z) U.obj)
    (hX : classesG (fieldPointed κ β z) U.obj (Quotient.mk _ X) = e₀ κ β z U x)
    (T : ℕ → Type)
    (e : ∀ k : ℕ, MarkedClasses (pullG (pointedPoint κ β z k) U.obj) X ≃ T k)
    (g : ∀ k l : ℕ, ((Fin k → κ) →ₗ[κ] (Fin l → κ)) → T k → T l)
    (he : ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
      (Y : Marked (pullG (pointedPoint κ β z k) U.obj) X)
      (m : (pullG (pointedPoint κ β z l) U.obj).obj
        ((pullG (pointedMap κ β z φ) U.obj).obj Y.1) ≅ X),
      e l (Quotient.mk _ (⟨(pullG (pointedMap κ β z φ) U.obj).obj Y.1, m⟩ :
          Marked (pullG (pointedPoint κ β z l) U.obj) X)) =
        g k l φ (e k (Quotient.mk _ Y)))
    {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (y : fibre U κ β x k) :
    e l (eMarked κ β z U x X hX l (fibreMap U κ β x φ y)) =
      g k l φ (e k (eMarked κ β z U x X hX k y)) := by
  obtain ⟨Y, hY⟩ := Quotient.exists_rep (eMarked κ β z U x X hX k y)
  obtain ⟨m⟩ := cmFirstOrderMarked_pullback_nonempty D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor κ β z U φ X Y
  have hy : (eMarked κ β z U x X hX k).symm (Quotient.mk _ Y) = y := by
    rw [hY, Equiv.symm_apply_apply]
  have hmap := tangentFibreMarkedEquiv_map_mk D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor κ β z U x X hX φ Y m
  rw [hy] at hmap
  rw [hmap, ← hY]
  exact he k l φ Y m

end Coordinates

/-- Marked coordinates on the normalized groupoid prove the tangent forms comparison
on the original presheaf of classes, with its actual coefficient maps. -/
theorem cmTangentFormsStatement_of_marked
    (hMarked : CMMarkedTangentFormsStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor) :
    CMTangentFormsStatement D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor := by
  let := auxiliaryStarRing D C
  intro hdiv hn U κ _ β x
  obtain ⟨X, hX⟩ := cmFieldClassPointedEquiv_exists_rep D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor κ β (cmResidueClosurePoint κ) U x
  obtain ⟨e, he⟩ := hMarked hdiv hn U κ β X
  let B := X.obj.representative.1.actionObj
  let ρ := cmLieCovectorAction β B.abelianScheme B.action
  refine ⟨B, cmFieldPointedRepresentative_condition D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h htor
      κ β (cmResidueClosurePoint κ) U X,
    cmFieldPointedRepresentative_actionClass D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor κ β (cmResidueClosurePoint κ) U x X hX,
    fun k => (eMarked κ β (cmResidueClosurePoint κ) U x X hX k).trans (e k), ?_⟩
  intro k l φ y
  exact tangentFibreMarkedEquiv_coordinates_natural D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor κ β (cmResidueClosurePoint κ) U x X hX
    (fun k => forms ρ (I := Fin k → κ)) e (fun _ _ φ => mapCoefficients ρ φ) he φ y

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
