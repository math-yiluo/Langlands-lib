import Langlands.Shimura.PEL.HarrisTaylorCMClassicalCoefficientEvaluation
import Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison
import Langlands.Cohomology.DiscreteProductSubopenRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalTrivialization
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalIntegralSections
import Langlands.Cohomology.DivisibleSystem.HarrisLatticeHom

/-! # Acyclicity of the torsion coefficients on the vertex-star cover -/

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

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Every point of the complex points of a level is the class of a point of the domain. -/
theorem cmHarrisComplexProjection_surjective (U : SmallCMLevel D) :
    Function.Surjective (cmHarrisComplexProjection D C U) := by
  intro y
  exact Quotient.exists_rep y

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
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

set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints ((cmHarrisComplexOverTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U)
set_option hygiene false in
local notation "baseHomeo" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u U
set_option hygiene false in
local notation "UO(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j

/-- A point of an open of the complex level lifts to the domain over the induced open of the
Betti level, on the copy that contains the point. -/
theorem cmHarrisCoefficientComponentOpen_exists_lift (O : Opens Xcl) (y : O) :
    ∃ x : C.Domain × D.rationalInvolution.FiniteAdelicPoints,
      cmHarrisComplexProjection D C U x ∈ (UO(O, (baseHomeo y.1).1) : Set _) := by
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  let _ : TopologicalSpace u.index := ⊥
  obtain ⟨x, hx⟩ := cmHarrisComplexProjection_surjective D C U (baseHomeo y.1).2
  refine ⟨x, ?_⟩
  rw [hx]
  change (baseHomeo).symm ((baseHomeo y.1).1, (baseHomeo y.1).2) ∈ (O : Set Xcl)
  rw [Prod.mk.eta, Homeomorph.symm_apply_apply]
  exact y.2

variable {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence
  geometry hRigid

open Langlands.Cohomology.SiteCech in
/-- Given the vanishing of the cohomology of constant sheaves on contractible paracompact
spaces, each torsion coefficient sheaf is acyclic for every Čech term functor of the
vertex-star cover of a finite triangulation of the complex level. -/
theorem cmHarrisTopologicalCoefficient_termAcyclic
    (vanishing : ContractibleConstantSheafAcyclicityStatement.{0})
    (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl]
    (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) (i : ℕᵒᵖ) :
    ComplexDerivedComparison.TermAcyclic
      (finiteOpenCoverCochains T.vertexOpenStar hT (HarrisCoefficientIntegers K p))
      ((topSystem).obj i) := by
  apply termAcyclic_vertexStars (HarrisCoefficientIntegers K p) T hT vanishing
  intro k α V hne
  have := contractibleSpace_openTupleIntersection_vertexStars T k α hne
  obtain ⟨y⟩ := hne
  obtain ⟨x, hx⟩ := cmHarrisCoefficientComponentOpen_exists_lift D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U u _ y
  exact ⟨_, ⟨cmHarrisTopologicalCoefficientOnOpenConstantIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
    hRigid u (openTupleIntersection T.vertexOpenStar k α) _ ⟨x, hx⟩ i⟩⟩

local instance finiteCoverAcyclicityIndexTopology : TopologicalSpace u.index := ⊥
local instance finiteCoverAcyclicityIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance finiteCoverAcyclicityIndexFinite : Finite u.index := u.finite_index

set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "Abetti" => DiscreteProductModuleSheaf.replicatedSheaf (X := Xcl) (Y := Sh)
  baseHomeo K (cmHarrisLocalSystem D C ρ U)

open Langlands.Cohomology.SiteCech Langlands.Cohomology.DiscreteProductModuleSheaf in
include p existence geometry hRigid in
/-- Given the vanishing of the cohomology of constant sheaves on contractible paracompact
spaces, the rational Betti sheaf repeated on the copies of the uniformization is acyclic for
every Čech term functor of the vertex-star cover of a finite triangulation. -/
theorem cmHarrisReplicatedBetti_termAcyclic [LocallyConnectedSpace C.Domain]
    (vanishing : ContractibleConstantSheafAcyclicityStatement.{0})
    (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl]
    (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) :
    ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains T.vertexOpenStar hT K) Abetti := by
  apply termAcyclic_vertexStars_of_isZero K T hT
  intro k α hv m
  let V := openTupleIntersection T.vertexOpenStar k α
  obtain ⟨hc, hs, hp⟩ := vertexStarIntersection_properties T k α hv
  obtain ⟨y⟩ := hv
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  let j := (baseHomeo y.1).1
  have hpre : PreconnectedSpace V := inferInstance
  have hVj : V ≤ copyOpen baseHomeo j := by
    intro z hz
    change (baseHomeo z).1 = j
    exact PreconnectedSpace.constant (f := fun w : V => (baseHomeo w.1).1) hpre
      (continuous_fst.comp ((baseHomeo).continuous.comp continuous_subtype_val))
      (x := ⟨z, hz⟩) (y := y)
  let Wo : Opens Sh := Langlands.Topology.productComponentOpen baseHomeo V j
  let hW := subopenComponentHomeomorph baseHomeo j V hVj
  have : ContractibleSpace Wo := hW.contractibleSpace
  have : StronglyLocallyContractibleSpace Wo := hW.isOpenEmbedding.stronglyLocallyContractibleSpace
  have : ParacompactSpace Wo := hW.paracompactSpace_iff.mpr hp
  have : PreconnectedSpace Wo := inferInstance
  have : T2Space Wo := hW.isEmbedding.t2Space
  have hI (x : cmHarrisComplexProjection D C U ⁻¹' (Wo : Set Sh)) :=
    (cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u V j x).2
  let eC := cmHarrisBettiSheafRestrictionConstantIso D C ρ U Wo
    (fun x => (cmHarrisRationalBettiEvaluationEquiv D C ρ p U Wo x (hI x)).bijective)
  let F := cmHarrisLocalSystem D C ρ U
  let e1 := (TopologicalDerivedSections.ordinaryCohomology (TopCat.of V) K (m + 1)).mapIso
    (replicatedSheafSubopenRestrictionIso baseHomeo K F j V hVj)
  let e2 := (SheafCohomologyHomeomorph.ordinaryCohomologyIso
    (TopCat.isoOfHomeo (X := TopCat.of Wo) (Y := TopCat.of V) hW) K (m + 1)).app
      ((OpenDerivedEvaluation.restrict Wo K).obj F)
  let e3 := (TopologicalDerivedSections.ordinaryCohomology (TopCat.of Wo) K (m + 1)).mapIso eC
  exact (vanishing (TopCat.of Wo) K _ m).of_iso (e1 ≪≫ e2.symm ≪≫ e3)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The transported Harris lattice is a finitely generated module over the coefficient ring. -/
theorem cmHarrisBettiLattice_moduleFinite (g : D.rationalInvolution.FiniteAdelicPoints) :
    Module.Finite (HarrisCoefficientIntegers K p) (cmHarrisBettiLattice D ρ p U g) := by
  have : Module.Finite (HarrisCoefficientIntegers K p)
      (harrisLattice ρ p (CompactOpenLevel.inverseOpposite U.obj)) :=
    Module.Finite.of_basis (Langlands.Cohomology.DivisibleSystem.harrisLatticeBasis ρ p _)
  exact Module.Finite.equiv (cmHarrisBettiLatticeFrame D ρ p U g)

private theorem moduleFinite_of_subsingleton (R M : Type) [Semiring R] [AddCommMonoid M]
    [Module R M] [Subsingleton M] : Module.Finite R M :=
  ⟨⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_top, iff_true]
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _⟩⟩

open Langlands.Cohomology.SiteCech in
include existence geometry hRigid in
/-- The sections of the integral coefficient sheaf over every vertex-star intersection
form a finitely generated module. -/
theorem cmHarrisIntegralSections_moduleFinite [LocallyConnectedSpace C.Domain]
    (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl] (k : ℕ)
    (α : Fin (k + 1) → Fin T.vertices) :
    Module.Finite (HarrisCoefficientIntegers K p)
      ((cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p existence geometry hRigid u).obj.obj
          (op (openTupleIntersection T.vertexOpenStar k α))) := by
  let O := openTupleIntersection T.vertexOpenStar k α
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  have hj (j : u.index) : Module.Finite (HarrisCoefficientIntegers K p)
      (cmHarrisIntegralBettiLocalSections D C ρ p U (UO(O, j) : Set Sh)) := by
    by_cases hU : Nonempty (cmHarrisComplexProjection D C U ⁻¹' (UO(O, j) : Set Sh))
    · obtain ⟨x⟩ := hU
      have hO : Nonempty O := ⟨⟨(baseHomeo).symm (j, cmHarrisComplexProjection D C U x.1),
        x.property⟩⟩
      have hc : ContractibleSpace O := (vertexStarIntersection_properties T k α hO).1
      have := cmHarrisBettiLattice_moduleFinite D U ρ p (x : _).1.2
      exact Module.Finite.equiv (LinearEquiv.ofBijective _
        (cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j
            x)).symm
    · have : IsEmpty (cmHarrisComplexProjection D C U ⁻¹' (UO(O, j) : Set Sh)) :=
        not_nonempty_iff.mp hU
      have : Subsingleton (cmHarrisIntegralBettiLocalSections D C ρ p U (UO(O, j) : Set Sh)) :=
        ⟨fun a b => Subtype.ext (funext fun x => isEmptyElim x)⟩
      exact moduleFinite_of_subsingleton _ _
  have hpi : Module.Finite (HarrisCoefficientIntegers K p)
      (∀ j : u.index, cmHarrisIntegralBettiLocalSections D C ρ p U (UO(O, j) : Set Sh)) :=
    Module.Finite.pi
  exact @Module.Finite.equiv _ _ _ _ _ _ _ _ hpi (cmHarrisTopologicalIntegralSectionsIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
    hRigid u O).toLinearEquiv.symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
