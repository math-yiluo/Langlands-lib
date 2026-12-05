import Langlands.Shimura.PEL.HarrisTaylorCMTangentGraphComparison
import Langlands.Shimura.PEL.HarrisTaylorCMMarkedLevelComposition
import Langlands.Shimura.PEL.HarrisTaylorCMTangentMarkedNaturality
import Langlands.Shimura.PEL.PolarizedWeilMarkedScalarCoherence

/-! # Hodge marks of first-order representatives after a coefficient map -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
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

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.FirstOrderLifts Langlands.LinearAlgebra
open Langlands.LinearAlgebra.SquareZeroTensorGraph Langlands.LinearAlgebra.SquareZeroGraphPairing
open Langlands.Algebra.RosatiSymmetric Langlands.Shimura.PEL.PolarizedWeilLevel

set_option quotPrecheck false

local notation "pullG" => cmPointedLevelGroupoidPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor
local notation "fieldTest" => cmFieldPointedTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderPoint" => cmFirstOrderPointedPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "orderMap" => cmFirstOrderPointedMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality

variable {κ : Type} [Field κ] [Algebra ℚ κ] (γ₀ : Spec (.of κ) ⟶ Spec (.of F))
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Spec (.of κ))
  (K : SmallCMLevel D)
  (Y : CMPointedLevelGroupoid D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor
    (cmFieldPointedTest D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality κ γ₀ z) K.obj)

local notation "pt" k => orderPoint κ γ₀ z k
local notation "gₒ" φ => orderMap κ γ₀ z φ
local notation "reduceG" k => pullG (pt k) K.obj
local notation "starA" => auxiliaryStarRing D C
local notation "Yₜ" => cmFieldRepresentative D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor γ₀ z K.obj Y
local notation "Bκ" => (letI := auxiliaryStarRing D C; (Yₜ).actionObj.abelianScheme)
local notation "R[" k "]" => TrivSqZeroExt κ (Fin k → κ)
local notation "J[" k "]" => TrivSqZeroExt.kerIdeal κ (Fin k → κ)
local notation "bₒ" k => Spec.map (fstMap κ k)
local notation "sₒ" k => Spec.map (constMap κ k)
local notation "tₒ" φ => Spec.map (tangentMap κ φ)
local notation "qₒ" k => quotientBaseMap J[k]
local notation "res" k => coefficientResidueSchemeIso κ k
local notation "jₒ" k => constantReductionIso (sₒ k) (qₒ k) (coefficientQuotient_comp_constant κ k) Bκ
local notation "Bₛ" k => (AbelianScheme.baseChange (sₒ k)).obj Bκ
local notation "hJ" k => kerIdeal_mul_self κ k
local notation "rMark" => cmPointedRationalMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor K.obj
local notation "aIso" => cmPointedPullbackAbelianIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor K.obj
local notation "hodgeMark" => cmFirstOrderHodgeMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K.obj Y

/-- The rational residue marking of a marked first-order representative, with
values in the field-level reference over the spectrum of the residue field. -/
def cmFirstOrderResidueMark {k : ℕ} (X : Marked (reduceG k) Y) :
    letI := starA
    Rationalization.of ((AbelianScheme.baseChange (bₒ k)).obj
        X.1.obj.representative.1.actionObj.abelianScheme) ≅ Rationalization.of Bκ :=
  letI := starA
  rMark (pt k) X.2

local notation "resMark" => cmFirstOrderResidueMark D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K Y

/-- The rationalized comparison of the pointed pullback of a first-order
representative along a coefficient map with its scalar extension. -/
def cmFirstOrderCoefficientIso {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (X : Marked (reduceG k) Y) :
    letI := starA
    Rationalization.of ((AbelianScheme.baseChange (tₒ φ)).obj
        X.1.obj.representative.1.actionObj.abelianScheme) ≅
      Rationalization.of ((pullG (gₒ φ) K.obj).obj X.1).obj.representative.1.actionObj.abelianScheme :=
  letI := starA
  (rationalization _).mapIso (aIso (gₒ φ) X.1)

local notation "cIso" => cmFirstOrderCoefficientIso D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor γ₀ z K Y

local notation "P" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationStability

set_option maxHeartbeats 600000 in
/-- The first-order Hodge mark is the reference marking attached to the
residue marking. -/
theorem cmFirstOrderHodgeMark_eq_reference {k : ℕ} (X : Marked (reduceG k) Y) :
    letI := starA
    hodgeMark k X = polarizedReferenceMarkEquiv P (bₒ k) (res k) (coefficientResidueSchemeIso_comp κ k)
      Yₜ (jₒ k) X.1.obj.representative.1 (resMark X) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The first-order Hodge mark is the residue marking moved to the quotient
presentation and compared with the constant reference. -/
theorem cmFirstOrderHodgeMark_eq {k : ℕ} (X : Marked (reduceG k) Y) :
    hodgeMark k X =
      rationalMarkChangeReduction (bₒ k) (res k) (coefficientResidueSchemeIso_comp κ k) (resMark X) ≪≫
        ((rationalization _).mapIso (jₒ k)).symm := by
  letI := starA
  have r := polarizedReferenceMarkEquiv_apply P (bₒ k) (res k) (coefficientResidueSchemeIso_comp κ k)
    Yₜ (jₒ k) X.1.obj.representative.1 (resMark X)
  exact (cmFirstOrderHodgeMark_eq_reference D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor γ₀ z K Y X).trans r

set_option maxHeartbeats 3000000 in
/-- After a coefficient map the pulled-back representative can be marked so
that its residue marking is the old residue marking, composed with the
comparison of successive and direct pullback to the residue field. -/
theorem exists_cmFirstOrderResidueMark_comp {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (X : Marked (reduceG k) Y) :
    letI := starA
    ∃ m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y,
      rationalBaseChangeIso (bₒ l) (cIso φ X) ≪≫ resMark (⟨_, m⟩ : Marked (reduceG l) Y) =
        (rationalization (Spec (.of κ))).mapIso (constantReductionIso (tₒ φ) (bₒ l)
          (fstMap_comp_tangentMap_spec φ) X.1.obj.representative.1.actionObj.abelianScheme) ≪≫
          resMark X := by
  letI := starA
  have r := exists_cmPointedMark_comp D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor K.obj (gₒ φ) (pt l) (pt k)
    (cmFirstOrderPointedPoint_comp_cmFirstOrderPointedMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality κ γ₀ z φ) X.2
  exact r

set_option maxHeartbeats 3000000 in
/-- After a coefficient map the pulled-back representative can be marked so
that its Hodge mark is the direct scalar extension of the old Hodge mark. -/
theorem exists_cmFirstOrderHodgeMark_coefficient {k l : ℕ} (φ : (Fin k → κ) →ₗ[κ] (Fin l → κ))
    (X : Marked (reduceG k) Y) :
    letI := starA
    letI := coefficientAlgebra φ
    letI := coefficientAlgebra_tower φ
    letI := coefficientAlgebra_tower_rat φ
    ∃ m : (reduceG l).obj ((pullG (gₒ φ) K.obj).obj X.1) ≅ Y,
      rationalBaseChangeIso (qₒ l) (cIso φ X) ≪≫ hodgeMark l (⟨_, m⟩ : Marked (reduceG l) Y) =
        scalarDirectMark (R := R[k]) (T := R[l]) (coefficientAlgebra_preservesIdeal φ) Bκ
          (hodgeMark k X) := by
  letI := starA
  letI := coefficientAlgebra φ
  letI := coefficientAlgebra_tower φ
  letI := coefficientAlgebra_tower_rat φ
  obtain ⟨m, hm⟩ := exists_cmFirstOrderResidueMark_comp D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor γ₀ z K Y φ X
  refine ⟨m, ?_⟩
  have ht := (rationalMarkChangeReduction_comp_iff (bₒ l) (res l) (coefficientResidueSchemeIso_comp κ l)
    ((rationalization (Spec (.of κ))).mapIso (constantReductionIso (tₒ φ) (bₒ l)
      (fstMap_comp_tangentMap_spec φ) X.1.obj.representative.1.actionObj.abelianScheme) ≪≫ resMark X)
    (resMark (⟨_, m⟩ : Marked (reduceG l) Y)) (cIso φ X)).mpr hm
  have h₂ := congrArg (fun c => c ≪≫ ((rationalization _).mapIso (jₒ l)).symm) ht
  have h₃ := quotientReferenceMark_coefficient φ X.1.obj.representative.1.actionObj.abelianScheme Bκ
    (resMark X)
  rw [cmFirstOrderHodgeMark_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
      γ₀ z K Y (⟨_, m⟩ : Marked (reduceG l) Y),
    cmFirstOrderHodgeMark_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
      γ₀ z K Y X]
  exact (Iso.trans_assoc _ _ _).symm.trans (h₂.trans h₃)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
