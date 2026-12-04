import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSmoothCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMScaledAnalyticCompactCohomology
import Langlands.Cohomology.DivisibleSystem.ContinuousLimit
import Langlands.Geometry.Analytic.CoefficientActionContinuityProof
import Langlands.Geometry.Analytic.GroundFieldExtensionEtaleProof
import Langlands.Geometry.Analytic.StrongEtaleSmallIndexComparisonProof

/-! # Adic cohomology of the smooth unramified Galois coefficient system -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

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

open Langlands.Analytic (CompleteUltrametricField SpaceOverField)
open Langlands.Analytic.SpaceOverField
open Langlands.Analytic.SaturatedAtlasPresentation
  (groundFieldExtensionEtale strongEtaleSmallIndexComparison)
open Langlands.Global.FiniteCompletion
open Langlands.Sheaf.Equivariant
open Langlands.Shimura.Coefficients

variable (v : Global.FinitePlace F)

local notation "continuity" => coefficientActionContinuityStatement.{0, 0, 0}
local notation "extensionEtale" => groundFieldExtensionEtale.{0, 0, 0}
local notation "smallIndex" => strongEtaleSmallIndexComparison.{0}

variable (U : SmallCMLevel D)
  [refinements : (semilinearCompactLiftSystem
    ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v coefficientActionContinuityStatement.{0, 0, 0}).obj U).obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology
      ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v coefficientActionContinuityStatement.{0, 0, 0}).obj U).obj.ρAut)]
include refinements

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

open Langlands.Cohomology
open Langlands.Global AdelicFunctoriality

local notation "galois" => UnramifiedGaloisGroup v
local notation "RingLift" => ULift.{1, 0} (HarrisCoefficientIntegers K p)

/-- The diagram of torsion cohomology with the unramified Galois action, after forgetting
smoothness as a property of the objects. -/
def cmUnramifiedHarrisCohomologyActions (degree : ℕ) :
    ℕᵒᵖ ⥤ Action (ModuleCat.{1} RingLift) galois :=
  cmUnramifiedHarrisSmoothCohomology D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q v continuity extensionEtale U (refinements := refinements) smallIndex ρ p
    (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry hRigid degree ⋙
    SmoothRep.toRep ⋙ Rep.RepToAction RingLift galois

local notation "stageActions" => cmUnramifiedHarrisCohomologyActions D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v U (refinements := refinements) ρ p existence geometry hRigid

/-- The inverse limit of the torsion cohomology in the category of modules with an action
of the unramified Galois group. -/
def cmUnramifiedHarrisAdicCohomology (degree : ℕ) :
    Action (ModuleCat.{1} RingLift) galois :=
  limit (stageActions degree)

local notation "adicCohomology" => cmUnramifiedHarrisAdicCohomology D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v U (refinements := refinements) ρ p existence geometry hRigid

/-- The projection onto a stage of the torsion cohomology commutes with the Galois action. -/
def cmUnramifiedHarrisAdicCohomologyπ (degree : ℕ) (i : ℕᵒᵖ) :
    adicCohomology degree ⟶ (stageActions degree).obj i :=
  limit.π (stageActions degree) i

/-- The carrier of the inverse limit with the topology induced by all projections to
its discrete torsion stages. -/
abbrev CMUnramifiedHarrisAdicSpace (degree : ℕ) : Type 1 :=
  ContinuousLimit.ConeSpace (limit.cone (stageActions degree))

local notation "adicSpace" => CMUnramifiedHarrisAdicSpace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v U (refinements := refinements) ρ p existence geometry hRigid

instance (degree : ℕ) : T2Space (adicSpace degree) :=
  ContinuousLimit.t2Space_of_isLimit (limit.isLimit (stageActions degree))

/-- Smoothness of the torsion stages makes the action on the torsion limit jointly continuous. -/
theorem continuous_cmUnramifiedHarrisAdicAction (degree : ℕ) :
    Continuous (fun x : galois × adicSpace degree =>
      ContinuousLimit.act (limit.cone (stageActions degree)) x.1 x.2) := by
  refine ContinuousLimit.continuous_action _ (fun i => ?_)
  exact ((cmUnramifiedHarrisSmoothCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v continuity extensionEtale U (refinements := refinements)
    smallIndex ρ p (harrisCoefficientPrime p) (harrisCoefficientPrime_ne_zero p) existence geometry
    hRigid degree).obj i).isSmooth

/-- Extension of scalars of the inverse limit through the component at a place above `p`,
with the induced action of the unramified Galois group. -/
def cmUnramifiedHarrisLambdaCohomology (l : FinitePlacesAbove K p) (degree : ℕ) :
    Action (ModuleCat.{1} (FiniteCompletion K l.1)) galois :=
  ((ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)).mapAction galois).obj
    (adicCohomology degree)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
