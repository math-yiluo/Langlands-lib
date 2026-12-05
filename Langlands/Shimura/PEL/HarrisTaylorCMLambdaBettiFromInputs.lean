import Langlands.Shimura.PEL.HarrisTaylorCMVertexStarCochains
import Langlands.Shimura.PEL.HarrisTaylorCMComplexLevelTriangulation
import Langlands.Shimura.Unitary.HarrisArchimedeanLocalConnected
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.Cohomology.ContractibleConstantSheafProof
import Langlands.Topology.SemialgebraicTriangulation.Reduction
import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyProof
import Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionProof
import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShearProof
import Langlands.Topology.SemialgebraicTriangulation.SectionLiftProof

/-! # The λ-adic and Betti cohomology of a Harris level from the topological inputs -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- The comparison of the `λ`-adic and Betti cohomology of a Harris level follows from the
Artin comparison theorem, the acyclicity of constant sheaves on contractible paracompact
spaces and the triangulation of compact real algebraic sets. -/
theorem cmHarrisLambdaBettiComparison_of_inputs
    (artin : Langlands.Cohomology.ArtinComparison.ArtinCohomologyComparisonStatement)
    (vanishing : Langlands.Cohomology.ContractibleConstantSheafAcyclicityStatement.{0})
    (htri : Langlands.Topology.CompactRealAlgebraicTriangulationStatement) :
    CMHarrisLambdaBettiComparisonStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro u _ p _ _ l i
  have : LocallyConnectedSpace C.Domain :=
    Langlands.Shimura.CentralSimpleUnitaryData.locallyConnectedSpace_harrisDomain D C
  have : T2Space (Langlands.Cohomology.ArtinComparison.complexPoints
      ((cmHarrisComplexOverTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q u.embedding).obj U)) :=
    cmHarrisComplexLevel_t2Space D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q u.embedding U
  obtain ⟨T⟩ := cmHarrisComplexLevel_finiteTriangulation D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding U htri
  have hT : ∀ x, ∃ v, x ∈ T.vertexOpenStar v := fun x =>
    Set.mem_iUnion.mp (T.iUnion_vertexOpenStar.symm ▸ Set.mem_univ x)
  let P := cmHarrisFiniteBettiCochainsOfOpenCover D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ p U existence geometry (hRigid U) u
    T.vertexOpenStar hT
    (cmHarrisIntegralSections_moduleFinite D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry (hRigid U) T)
    (cmHarrisIntegralCochainReductionIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry (hRigid U) T hT)
    (cmHarrisTopologicalCoefficient_termAcyclic D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry (hRigid U)
      vanishing T hT)
    (cmHarrisReplicatedBetti_termAcyclic D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry (hRigid U)
      vanishing T hT)
    (cmHarrisVertexStarScalarCochainIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry (hRigid U) T hT)
  exact ⟨cmHarrisLambdaBettiOfFiniteCochains.{wS, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ p U existence geometry (hRigid U) u artin P l i⟩

/-- The comparison of the `λ`-adic and Betti cohomology of a Harris level follows from the
Artin comparison theorem and the triangulation of compact real algebraic sets; the acyclicity
input is the Library theorem `contractibleConstantSheafAcyclicity`. -/
theorem cmHarrisLambdaBettiComparison_of_artin_triangulation
    (artin : Langlands.Cohomology.ArtinComparison.ArtinCohomologyComparisonStatement)
    (htri : Langlands.Topology.CompactRealAlgebraicTriangulationStatement) :
    CMHarrisLambdaBettiComparisonStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U :=
  cmHarrisLambdaBettiComparison_of_inputs D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry hRigid U artin
    Langlands.Cohomology.contractibleConstantSheafAcyclicity.{0} htri

/-- The comparison of the `λ`-adic and Betti cohomology of a Harris level follows from the
Artin comparison theorem; acyclicity is `contractibleConstantSheafAcyclicity` and the
triangulation of compact real algebraic sets is `compactRealAlgebraicTriangulationReduction`
applied to its four proved inputs. -/
theorem cmHarrisLambdaBettiComparison_of_artin
    (artin : Langlands.Cohomology.ArtinComparison.ArtinCohomologyComparisonStatement) :
    CMHarrisLambdaBettiComparisonStatement.{wS, wR} D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ρ existence geometry hRigid U :=
  cmHarrisLambdaBettiComparison_of_artin_triangulation D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
    artin
    (Langlands.Topology.SemialgebraicTriangulation.compactRealAlgebraicTriangulationReduction
      Langlands.Topology.SemialgebraicTriangulation.cylindricalAdjacency
      Langlands.Topology.SemialgebraicTriangulation.barycentricSubdivision
      Langlands.Topology.SemialgebraicTriangulation.quasiMonicShear
      Langlands.Topology.SemialgebraicTriangulation.sectionLiftTriangulation)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
