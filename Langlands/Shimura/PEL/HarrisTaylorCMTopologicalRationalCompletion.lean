import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalCompletedCoefficients
import Langlands.Cohomology.DiscreteProductModuleSheafScalars

/-! # Rational Betti coefficients on complex Harris levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.Cohomology.DiscreteProductModuleSheaf Langlands.Cohomology.TopologicalDerivedSections
open Langlands.Global AdelicFunctoriality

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
    (harrisCMSection E (algebraMap L F) τ₀)) [Module.Finite ℚ A]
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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)

set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints ((cmHarrisComplexOverTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U)

variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "e" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u U

private local instance : TopologicalSpace u.index := ⊥
private local instance : DiscreteTopology u.index := ⟨rfl⟩
private local instance : Finite u.index := u.finite_index

set_option hygiene false in
local notation "Abetti" => replicatedSheaf (X := Xcl) (Y := Sh)
  e K (cmHarrisLocalSystem D C ρ U)
set_option hygiene false in
local notation "Acomp" => cmHarrisTopologicalCompletedBettiSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p l

/-- The rational-to-completed coefficient morphism on the complex scheme
points is obtained by copying the coefficient morphism on the quotient. -/
def cmHarrisTopologicalRationalToCompleted :
    Abetti ⟶ (Langlands.Sheaf.RestrictScalarsSheaf.functor (X := Xcl) (algebraMap K S)).obj Acomp :=
  replicatedSheafScalarMap (X := Xcl) (Y := Sh) e (algebraMap K S)
    (cmHarrisRationalBettiSheafToCompleted D C ρ p l U)

/-- The canonical scalar-extension map on ordinary cohomology induced by
the rational Betti coefficient morphism on the complex scheme points. -/
def cmHarrisTopologicalRationalCohomologyToCompleted (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap K S)).obj ((ordinaryCohomology Xcl K i).obj Abetti) ⟶
      (ordinaryCohomology Xcl S i).obj Acomp :=
  cohomologyScalarExtensionMap (algebraMap K S) Xcl i
    (cmHarrisTopologicalRationalToCompleted D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p l)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
