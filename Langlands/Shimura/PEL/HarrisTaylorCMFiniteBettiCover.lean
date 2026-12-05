import Langlands.Shimura.PEL.HarrisTaylorCMFiniteBettiComparison
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalIntegralSections
import Langlands.Cohomology.DiscreteProductModuleSheaf
import Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison

/-! # The finite open-cover models for the Harris comparison -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Opposite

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

local instance finiteBettiCoverIndexTopology : TopologicalSpace u.index := ⊥
local instance finiteBettiCoverIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance finiteBettiCoverIndexFinite : Finite u.index := u.finite_index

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

variable {k : ℕ} (V : Fin k → Opens classicalLevel)
  (hV : ∀ x : classicalLevel, ∃ i : Fin k, x ∈ V i)

set_option hygiene false in
local notation "Cech(" r ")" => finiteOpenCoverCochains V hV r
set_option hygiene false in
local notation "Cint" => (Cech(R)).obj Aint
set_option hygiene false in
local notation "Cbetti" => (Cech(K)).obj Abetti

variable
  (finiteInt : ∀ n (α : Fin (n + 1) → Fin k),
    Module.Finite R ((Aint).obj.obj (op (openTupleIntersection V n α))))
  (reductionIso : reductionTower ℓ Cint ≅ topSystem ⋙ Cech(R))
  (torAcyclic : ∀ j, ComplexDerivedComparison.TermAcyclic (Cech(R)) ((topSystem).obj j))
  (bettiAcyclic : ComplexDerivedComparison.TermAcyclic (Cech(K)) Abetti)
  (scalarIso : ∀ l : FinitePlacesAbove K p,
    ((extendR l).mapHomologicalComplex (.up ℕ)).obj Cint ≅
      ((extendK l).mapHomologicalComplex (.up ℕ)).obj Cbetti)

/-- Finite open-cover acyclicity, reduction and scalar comparison assemble the two
cochain models on the actual complex space. -/
def cmHarrisFiniteBettiCochainsOfOpenCover :
    CMHarrisFiniteBettiCochains D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q ρ p U existence geometry hRigid u where
  integral := Cint
  rational := Cbetti
  finite_integral n := moduleFinite_finiteOpenCoverCochainTerm V hV R Aint n (finiteInt n)
  reductions n :=
    Functor.isoWhiskerRight reductionIso (HomologicalComplex.homologyFunctor _ _ n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftCompιIso
        (ComplexDerivedComparison.TermAcyclic (Cech(R))) topSystem torAcyclic).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (ObjectProperty.lift
        (ComplexDerivedComparison.TermAcyclic (Cech(R))) topSystem torAcyclic)
        (finiteOpenCoverCohomologyIso V hV R n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftCompιIso
        (ComplexDerivedComparison.TermAcyclic (Cech(R))) topSystem torAcyclic) _
  betti n := (finiteOpenCoverCohomologyIso V hV K n).app ⟨Abetti, bettiAcyclic⟩ ≪≫
    replicatedSheafCohomologyIso (X := classicalLevel) (Y := cmHarrisComplexPoints D C U) e K
      (cmHarrisLocalSystem D C ρ U) n
  scalars := scalarIso

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
