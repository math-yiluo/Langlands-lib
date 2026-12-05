import Langlands.Shimura.PEL.HarrisTaylorCMFiniteBettiCover
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSections
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSheafSections
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Langlands.Algebra.ExtendScalarsTensor

/-! # Scalar comparisons on analytic opens of the Harris level -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (U : SmallCMLevel D)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)


open Langlands.Cohomology.DivisibleSystem Langlands.Global AdelicFunctoriality
open scoped TensorProduct

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "Xbar" => ((geometricOver).obj U).left
set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "Xcomplex" => ((complexOver).obj U).left
set_option hygiene false in
local notation "classicalLevel" => ArtinComparison.complexPoints ((complexOver).obj U)
set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid
set_option hygiene false in
local notation "kLam" l:max => FiniteCompletion K (l).1
set_option hygiene false in
local notation "extendR" l:max => ModuleCat.extendScalars (harrisCoefficientComponentMap K p l)
set_option hygiene false in
local notation "extendK" l:max => ModuleCat.extendScalars (algebraMap K (kLam l))

open Langlands.Cohomology.SiteCech Langlands.Cohomology.DiscreteProductModuleSheaf
open Langlands.AlgebraicGeometry.PointTopology

local instance bettiScalarsIndexTopology : TopologicalSpace u.index := ⊥
local instance bettiScalarsIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩

variable [LocallyConnectedSpace C.Domain]

set_option hygiene false in
local notation "e" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u U
set_option hygiene false in
local notation "Aint" => cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u
set_option hygiene false in
local notation "Abetti" => replicatedSheaf (X := classicalLevel) (Y := cmHarrisComplexPoints D C U)
  e K (cmHarrisLocalSystem D C ρ U)

local instance bettiScalarsIndexFinite : Finite u.index := u.finite_index
local instance bettiScalarsIndexFintype : Fintype u.index := Fintype.ofFinite u.index

open scoped Classical

set_option hygiene false in
local notation "V(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j
set_option hygiene false in
local notation "IL(" O "," j ")" => cmHarrisIntegralBettiLocalSections D C ρ p U (V(O,j) : Set (cmHarrisComplexPoints D C U))
set_option hygiene false in
local notation "BS(" O "," j ")" => cmHarrisLocalSections D C ρ U (V(O,j) : Set (cmHarrisComplexPoints D C U))
set_option hygiene false in
local notation "IntIso(" O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "β" => cmHarrisLocalSystemPresheafIso D C ρ U

/-- The rational analytic sections are the product of the original rational Betti sections. -/
def cmHarrisTopologicalRationalBettiSectionsIso (O : Opens classicalLevel) :
    (Abetti).obj.obj (op O) ≅ ModuleCat.of K (∀ j : u.index, BS(O,j)) :=
  replicatedSheafSectionsIso (X := classicalLevel) (Y := cmHarrisComplexPoints D C U) e K
      (cmHarrisLocalSystem D C ρ U) O ≪≫
    (LinearEquiv.piCongrRight (fun j : u.index => ((β).app (op V(O,j))).toLinearEquiv)).toModuleIso

set_option hygiene false in
local notation "BettiIso(" O ")" => cmHarrisTopologicalRationalBettiSectionsIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ U u O
set_option hygiene false in
local notation "monoV(" b "," j ")" => cmHarrisCoefficientComponentOpen_mono D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U u b j

omit [Module.Finite K W] [LocallyConnectedSpace C.Domain] in
private theorem rationalSections_restrict {O O' : Opens classicalLevel} (b : O' ≤ O)
    (t : (Abetti).obj.obj (op O)) (j : u.index) :
    (BettiIso(O')).hom ((Abetti).obj.map (homOfLE b).op t) j =
      cmHarrisLocalSectionsRestrict D C ρ U (monoV(b,j)) ((BettiIso(O)).hom t j) := by
  change (β).hom.app (op V(O',j)) ((replicatedSheafSectionsIso (X := classicalLevel)
      (Y := cmHarrisComplexPoints D C U) e K (cmHarrisLocalSystem D C ρ U) O').hom
      ((Abetti).obj.map (homOfLE b).op t) j) = _
  rw [replicatedSheafSectionsIso_restrict, NatTrans.naturality_apply]
  rfl

variable (l : FinitePlacesAbove K p)

private local instance : Algebra R (kLam l) := harrisCoefficientComponentAlgebra K p l

set_option hygiene false in
local notation "Q(" O "," j ")" => cmHarrisComplexProjection D C U ⁻¹' (V(O,j) : Set (cmHarrisComplexPoints D C U))

private def integralCoordinates (O : Opens classicalLevel) :
    (extendR l).obj ((Aint).obj.obj (op O)) ≃ₗ[kLam l] (∀ j : u.index, kLam l ⊗[R] IL(O,j)) :=
  ((extendR l).mapIso (IntIso(O))).toLinearEquiv.trans <|
    (Langlands.Scheme.Modules.extendScalarsAlgebraEquiv (CommRingCat.of R) (CommRingCat.of (kLam l))
      (ModuleCat.of R (∀ j : u.index, IL(O,j)))).trans
        (TensorProduct.piRight R (kLam l) (kLam l) (fun j => IL(O,j)))

private def rationalCoordinates (O : Opens classicalLevel) :
    (extendK l).obj ((Abetti).obj.obj (op O)) ≃ₗ[kLam l] (∀ j : u.index, kLam l ⊗[K] BS(O,j)) :=
  (Langlands.Scheme.Modules.extendScalarsAlgebraEquiv (CommRingCat.of K) (CommRingCat.of (kLam l))
    ((Abetti).obj.obj (op O))).trans <|
  (LinearEquiv.baseChange K (kLam l) ((Abetti).obj.obj (op O)) (∀ j : u.index, BS(O,j))
    (BettiIso(O)).toLinearEquiv).trans
      (TensorProduct.piRight K (kLam l) (kLam l) (fun j => BS(O,j)))

/-- The scalar extensions of actual analytic integral and rational sections identify
through the componentwise comparison on the original Betti opens. -/
def cmHarrisTopologicalBettiSectionsScalarIso (O : Opens classicalLevel)
    (hconn : ∀ j, PreconnectedSpace (V(O,j)))
    (hI : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (V(O,j)) x))
    (hB : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U (V(O,j)) x)) :
    (extendR l).obj ((Aint).obj.obj (op O)) ≃ₗ[kLam l] (extendK l).obj ((Abetti).obj.obj (op O)) := by
  let E (j : u.index) : kLam l ⊗[R] IL(O,j) ≃ₗ[kLam l] kLam l ⊗[K] BS(O,j) := by
    letI := hconn j
    exact cmHarrisBettiLocalScalarIso D C ρ p U l (V(O,j)) (hI j) (hB j)
  exact (integralCoordinates D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q ρ p U existence geometry hRigid u l O).trans ((LinearEquiv.piCongrRight E).trans
      (rationalCoordinates D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q ρ p U u l O).symm)

set_option hygiene false in
local notation "cI(" O ")" => integralCoordinates D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor q ρ p U existence geometry hRigid u l O
set_option hygiene false in
local notation "cB(" O ")" => rationalCoordinates D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor q ρ p U u l O
set_option hygiene false in
local notation "Irestrict(" b "," j ")" => cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U
  _ (monoV(b,j))
set_option hygiene false in
local notation "Brestrict(" b "," j ")" => cmHarrisLocalSectionsRestrict D C ρ U (monoV(b,j))

private theorem integralCoordinates_restrict {O O' : Opens classicalLevel} (b : O' ≤ O)
    (t : (extendR l).obj ((Aint).obj.obj (op O))) (j : u.index) :
    cI(O') ((extendR l).map ((Aint).obj.map (homOfLE b).op) t) j =
      (Irestrict(b,j)).baseChange (kLam l) (cI(O) t j) := by
  induction t using TensorProduct.inductionOn with
  | tmul a t =>
    change ((show kLam l from a) ⊗ₜ[R] (IntIso(O')).hom ((Aint).obj.map (homOfLE b).op t) j) =
      (show kLam l from a) ⊗ₜ[R] (Irestrict(b,j)) ((IntIso(O)).hom t j)
    rw [cmHarrisTopologicalIntegralSectionsIso_restrict]
  | add t t' ht ht' => simp only [map_add, Pi.add_apply, ht, ht']

omit [Module.Finite K W] [LocallyConnectedSpace C.Domain] in
private theorem rationalCoordinates_restrict {O O' : Opens classicalLevel} (b : O' ≤ O)
    (t : (extendK l).obj ((Abetti).obj.obj (op O))) (j : u.index) :
    cB(O') ((extendK l).map ((Abetti).obj.map (homOfLE b).op) t) j =
      (Brestrict(b,j)).baseChange (kLam l) (cB(O) t j) := by
  induction t using TensorProduct.inductionOn with
  | tmul a t =>
    change ((show kLam l from a) ⊗ₜ[K] (BettiIso(O')).hom ((Abetti).obj.map (homOfLE b).op t) j) =
      (show kLam l from a) ⊗ₜ[K] (Brestrict(b,j)) ((BettiIso(O)).hom t j)
    rw [rationalSections_restrict]
  | add t t' ht ht' => simp only [map_add, Pi.add_apply, ht, ht']

set_option hygiene false in
local notation "γ(" O ")" => cmHarrisTopologicalBettiSectionsScalarIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ p U existence geometry hRigid u l O

private theorem scalarIso_coordinates (O : Opens classicalLevel)
    (hconn : ∀ j, PreconnectedSpace (V(O,j)))
    (hI : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (V(O,j)) x))
    (hB : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U (V(O,j)) x))
    (t : (extendR l).obj ((Aint).obj.obj (op O))) (j : u.index) :
    letI := hconn j
    cB(O) (γ(O) hconn hI hB t) j =
      cmHarrisBettiLocalScalarIso D C ρ p U l (V(O,j)) (hI j) (hB j) (cI(O) t j) := by
  dsimp only [cmHarrisTopologicalBettiSectionsScalarIso, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The analytic section comparisons after scalar extension commute with restriction of opens. -/
theorem cmHarrisTopologicalBettiSectionsScalarIso_restrict {O O' : Opens classicalLevel}
    (b : O' ≤ O) (hconn : ∀ j, PreconnectedSpace (V(O,j))) (hconn' : ∀ j, PreconnectedSpace (V(O',j)))
    (hI : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (V(O,j)) x))
    (hB : ∀ j (x : Q(O,j)), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U (V(O,j)) x))
    (hI' : ∀ j (x : Q(O',j)), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (V(O',j)) x))
    (hB' : ∀ j (x : Q(O',j)), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U (V(O',j)) x))
    (t : (extendR l).obj ((Aint).obj.obj (op O))) :
    γ(O') hconn' hI' hB' ((extendR l).map ((Aint).obj.map (homOfLE b).op) t) =
      (extendK l).map ((Abetti).obj.map (homOfLE b).op) (γ(O) hconn hI hB t) := by
  apply (cB(O')).injective
  funext j
  rw [scalarIso_coordinates, rationalCoordinates_restrict, scalarIso_coordinates, integralCoordinates_restrict]
  have := hconn j
  have := hconn' j
  exact cmHarrisBettiLocalScalarIso_restrict D C ρ p U l (V(O,j)) (hI j) (hB j)
    (monoV(b,j)) (hI' j) (hB' j) (cI(O) t j)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
