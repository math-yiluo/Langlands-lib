import Langlands.Shimura.PEL.HarrisTaylorCMTangentDimensionStatement
import Langlands.Shimura.PEL.HarrisTaylorCMFieldLieCotangent
import Langlands.Shimura.PEL.HarrisTaylorCMDvrPointedReduction
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedUnpointedForgetful
import Langlands.AbelianScheme.LieBaseChangeNaturalityProof
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The tangent-fibre comparison with polarized equivariant forms -/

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
open Langlands.Algebra.RosatiSymmetric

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

local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "test" => specTest D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality

local notation "fibre" => tangentFibre D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "fibreMap" => tangentFibreMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor

/-- Forget the level and polarization of the actual class over the spectrum of a field. -/
def cmFieldModuliActionClass (U : SmallCMLevel D) (κ : Type) [Field κ]
    (β : Spec (.of κ) ⟶ Spec (.of F))
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))) : D.HarrisTaylorCMActionClass C β := by
  let X := test κ β
  let Xc := connectedSpecTest D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality κ β
  let c : _root_.ConnectedComponents X.obj.left := _root_.ConnectedComponents.mk (IsLocalRing.closedPoint κ)
  let e := disconnectedClassTowerConnectedIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor X Xc.property c
  let forget := unpointedForgetCMAction D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (fun Y => (lieBaseChangeNaturalityStatements Y).1) Xc
  exact forget.app U.obj ((e.app U.obj).hom x)

/-- With the constant deformation as origin, the actual tangent fibres identify naturally
with Rosati-balanced symmetric forms on the Lie covectors of a representative. -/
def CMTangentFormsStatement : Prop :=
  letI := auxiliaryStarRing D C
  ∀ (_hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (_hn : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (U : SmallCMLevel D) (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (x : ((moduli).obj U).obj (Opposite.op (test κ β))),
    ∃ (B : RationalAlgebraAction (Spec (.of κ)) A)
      (hB : D.HarrisTaylorCMDeterminantDimensionCondition C β B.abelianScheme B.action),
      D.harrisTaylorCMActionClassOf C β B hB =
        cmFieldModuliActionClass D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality polarizationStability
          compatibility h htor U κ β x ∧
      ∃ e : ∀ k : ℕ, fibre U κ β x k ≃
          forms (cmLieCovectorAction β B.abelianScheme B.action) (I := Fin k → κ),
        ∀ (k l : ℕ) (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ)) (y : fibre U κ β x k),
          e l (fibreMap U κ β x φ y) =
            mapCoefficients (cmLieCovectorAction β B.abelianScheme B.action) φ (e k y)

/-- The natural comparison and the independent Lie rank computation together imply the
published tangent-dimension statement. -/
theorem cmTangentDimensionStatement_of_forms_and_rank
    (hForms : CMTangentFormsStatement D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor)
    (hRank : CMFieldLieCotangentRankStatement D C) :
    CMTangentDimensionStatement D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility h htor := by
  let := auxiliaryStarRing D C
  intro hdiv hn U κ _ β x
  obtain ⟨B, hB, _, e, he⟩ := hForms hdiv hn U κ β x
  let ρ := cmLieCovectorAction β B.abelianScheme B.action
  let W := cmFieldLieCotangent D C β B.abelianScheme B.action
  have hFinite : Module.Finite κ W := by
    have : Module.Finite κ (Module.Dual κ (FieldLie κ B.abelianScheme)) :=
      Subspace.instModuleDualFiniteDimensional (K := κ) (V := FieldLie κ B.abelianScheme)
    exact Module.Finite.quotient κ (relations ρ)
  refine ⟨W, inferInstance, inferInstance, hFinite, hRank κ β B.abelianScheme B.action hB,
    fun k => (e k).trans (homEquivForms ρ).symm.toEquiv, ?_⟩
  intro k l φ y
  change (homEquivForms ρ).symm (e l (fibreMap U κ β x φ y)) =
    φ.comp ((homEquivForms ρ).symm (e k y))
  rw [he k l φ y, homEquivForms_symm_natural]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
