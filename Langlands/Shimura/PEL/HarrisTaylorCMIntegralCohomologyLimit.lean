import Langlands.Shimura.PEL.HarrisTaylorCMVertexStarCochains
import Langlands.Shimura.PEL.HarrisTaylorCMComplexLevelTriangulation
import Langlands.Shimura.PEL.HarrisCoefficientCochainLimit
import Langlands.Shimura.Unitary.HarrisArchimedeanLocalConnected
import Langlands.Cohomology.OpenRestrictionLimits
import Langlands.Cohomology.SiteCech.FiniteOpenCoverLimits
import Langlands.Cohomology.ContractibleConstantSheafProof
import Langlands.Topology.SemialgebraicTriangulation.Reduction
import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacencyProof
import Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionProof
import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShearProof
import Langlands.Topology.SemialgebraicTriangulation.SectionLiftProof

/-! # Integral topological cohomology on a Harris level -/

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
open Langlands.Cohomology.DivisibleSystem Langlands.Cohomology.SiteCech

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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints ((cmHarrisComplexOverTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p

set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p

set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence
  geometry hRigid

set_option hygiene false in
local notation "H" i:arg => TopologicalDerivedSections.ordinaryCohomology Xcl R i

private theorem cmHarrisIntegralCoefficient_termAcyclic
    (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl]
    (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) :
    ComplexDerivedComparison.TermAcyclic
      (finiteOpenCoverCochains T.vertexOpenStar hT R) (limit topSystem) := by
  apply termAcyclic_vertexStars R T hT contractibleConstantSheafAcyclicity
  intro k α
  dsimp only
  intro hne
  let V := openTupleIntersection T.vertexOpenStar k α
  obtain ⟨hc, hlc, _⟩ := vertexStarIntersection_properties T k α hne
  have : ContractibleSpace V := hc
  have : StronglyLocallyContractibleSpace V := hlc
  obtain ⟨y⟩ := hne
  obtain ⟨x, hx⟩ := cmHarrisCoefficientComponentOpen_exists_lift D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U u V y
  refine ⟨_, ⟨OpenDerivedEvaluation.restrictLimitConstantIso V R topSystem (fun i => ?_)⟩⟩
  exact ⟨_, ⟨(cmHarrisTopologicalCoefficientOnOpenConstantIso D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p existence
    geometry hRigid u V _ ⟨x, hx⟩ i).symm⟩⟩

/-- The maps from the integral topological coefficient sheaf to its torsion stages
induce an isomorphism from ordinary cohomology to the inverse limit of torsion
cohomology at a Harris level. -/
theorem isIso_cmHarrisTopologicalIntegralCohomologyLimit (i : ℕ) :
    IsIso (limit.post topSystem (H i)) := by
  have : LocallyConnectedSpace C.Domain :=
    Langlands.Shimura.CentralSimpleUnitaryData.locallyConnectedSpace_harrisDomain D C
  have : T2Space Xcl :=
    cmHarrisComplexLevel_t2Space D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q u.embedding U
  let htri : Langlands.Topology.CompactRealAlgebraicTriangulationStatement :=
    Langlands.Topology.SemialgebraicTriangulation.compactRealAlgebraicTriangulationReduction
      Langlands.Topology.SemialgebraicTriangulation.cylindricalAdjacency
      Langlands.Topology.SemialgebraicTriangulation.barycentricSubdivision
      Langlands.Topology.SemialgebraicTriangulation.quasiMonicShear
      Langlands.Topology.SemialgebraicTriangulation.sectionLiftTriangulation
  obtain ⟨T⟩ := cmHarrisComplexLevel_finiteTriangulation D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding U htri
  have hT : ∀ x, ∃ v, x ∈ T.vertexOpenStar v := fun x =>
    Set.mem_iUnion.mp (T.iUnion_vertexOpenStar.symm ▸ Set.mem_univ x)
  let Cech := finiteOpenCoverCochains T.vertexOpenStar hT R
  let B := Cech.obj (limit topSystem)
  have hB (k : ℕ) : Module.Finite R (B.X k) :=
    moduleFinite_finiteOpenCoverCochainTerm T.vertexOpenStar hT R (limit topSystem) k
      (cmHarrisIntegralSections_moduleFinite D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U u ρ p existence geometry hRigid T k)
  let e := cmHarrisIntegralCochainReductionIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u ρ p existence geometry hRigid T hT
  have hf (r : ℕᵒᵖ) (k : ℕ) : Finite ((Cech.obj ((topSystem).obj r)).X k) := by
    let Ev := HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℕ) k
    let d := Ev.mapIso (e.app r).symm ≪≫ reductionCompIso ℓ Ev B r.unop
    have : Finite ((reductionTower ℓ (Ev.obj B)).obj (op r.unop)) :=
      finite_harrisCoefficientReduction K p (B.X k) r.unop
    exact Finite.of_injective d.hom ((ModuleCat.mono_iff_injective d.hom).mp inferInstance)
  exact isIso_finiteOpenCoverCohomologyLimit T.vertexOpenStar hT R topSystem i
    (cmHarrisTopologicalCoefficient_termAcyclic D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid
      contractibleConstantSheafAcyclicity T hT)
    (cmHarrisIntegralCoefficient_termAcyclic D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid T hT)
    (fun r => hf r _) (fun r => hf r i)

/-- The canonical integral cohomology comparison, whose forward map is induced
by the limit projections of the coefficient sheaves. -/
def cmHarrisTopologicalIntegralCohomologyLimitIso (i : ℕ) :
    (H i).obj (limit topSystem) ≅ limit (topSystem ⋙ H i) :=
  letI := isIso_cmHarrisTopologicalIntegralCohomologyLimit D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U u ρ p existence geometry
    hRigid i
  asIso (limit.post topSystem (H i))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
