import Langlands.Shimura.PEL.HarrisTaylorCMFiniteCoverAcyclicity
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalBettiScalars
import Langlands.Cohomology.SiteCech.FiniteOpenCoverReductions
import Langlands.Cohomology.SiteCech.FiniteOpenCoverScalars

/-! # Reductions and scalar extensions of the vertex-star cochains of a Harris level -/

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

section ReductionAlgebra

variable {R : Type} [CommRing R] (c : R)

/-- Surjectivity, annihilation by `c` and kernel the `c`-multiples transfer along a
commutative square of linear equivalences. -/
private theorem reduction_of_comm {M N M' N' : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    (f : M →ₗ[R] N) (f' : M' →ₗ[R] N') (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N')
    (hcomm : ∀ x, f' (eM x) = eN (f x))
    (h : Function.Surjective f' ∧ (∀ x, f' (c • x) = 0) ∧ ∀ x, f' x = 0 → ∃ y, c • y = x) :
    Function.Surjective f ∧ (∀ x, f (c • x) = 0) ∧ ∀ x, f x = 0 → ∃ y, c • y = x := by
  obtain ⟨hs, hz, hk⟩ := h
  refine ⟨fun y => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨x', hx'⟩ := hs (eN y)
    refine ⟨eM.symm x', eN.injective ?_⟩
    rw [← hcomm, LinearEquiv.apply_symm_apply, hx']
  · apply eN.injective
    rw [← hcomm, map_smul, hz, map_zero]
  · obtain ⟨y, hy⟩ := hk (eM x) (by rw [hcomm, hx, map_zero])
    refine ⟨eM.symm y, eM.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, hy]

/-- The three reduction properties hold for a product map when they hold factorwise. -/
private theorem reduction_pi {ι : Type} {M N : ι → Type}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] [∀ j, AddCommGroup (N j)]
    [∀ j, Module R (N j)] (f : ∀ j, M j →ₗ[R] N j)
    (h : ∀ j, Function.Surjective (f j) ∧ (∀ x, f j (c • x) = 0) ∧
      ∀ x, f j x = 0 → ∃ y, c • y = x) :
    Function.Surjective (LinearMap.pi fun j => (f j).comp (LinearMap.proj j)) ∧
      (∀ x, (LinearMap.pi fun j => (f j).comp (LinearMap.proj j)) (c • x) = 0) ∧
      ∀ x, (LinearMap.pi fun j => (f j).comp (LinearMap.proj j)) x = 0 → ∃ y, c • y = x := by
  refine ⟨fun y => ?_, fun x => ?_, fun x hx => ?_⟩
  · choose x hx using fun j => (h j).1 (y j)
    exact ⟨x, funext hx⟩
  · funext j
    exact (h j).2.1 (x j)
  · choose y hy using fun j => (h j).2.2 (x j) (congrFun hx j)
    exact ⟨y, funext hy⟩

end ReductionAlgebra

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.Cohomology.DivisibleSystem Langlands.Global AdelicFunctoriality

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
local notation "baseHomeo" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u U
set_option hygiene false in
local notation "UO(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j
set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence
  geometry hRigid
set_option hygiene false in
local notation "Aint" => cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u
set_option hygiene false in
local notation "cone(" O ")" => cmHarrisIntegralBettiSectionProductCone D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p u O
set_option hygiene false in
local notation "γ(" O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "β(" O ")" => cmHarrisTopologicalCoefficientSectionProductIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid
  u O

local instance vertexStarCochainsIndexTopology : TopologicalSpace u.index := ⊥
local instance vertexStarCochainsIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance vertexStarCochainsIndexFinite : Finite u.index := u.finite_index

variable [LocallyConnectedSpace C.Domain]

include existence geometry hRigid in
/-- On an open of the complex level that is contractible when nonempty, every finite reduction
of the integral Betti sections of one copy is surjective, kills the `ℓ^i`-multiples and has
exactly these as kernel: through evaluation at a lift it is the reduction of the lattice. -/
theorem cmHarrisBettiLatticeReduce_reduction (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) (j : u.index) (i : ℕᵒᵖ) :
    Function.Surjective (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ (UO(O,j)) i.unop) ∧
      (∀ s, cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ (UO(O,j)) i.unop
        (((ℓ : ℕ) : R) ^ i.unop • s) = 0) ∧
      ∀ s, cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ (UO(O,j)) i.unop s = 0 →
        ∃ t, ((ℓ : ℕ) : R) ^ i.unop • t = s := by
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  by_cases hU : Nonempty (cmHarrisComplexProjection D C U ⁻¹' (UO(O, j) : Set Sh))
  · obtain ⟨x⟩ := hU
    have hO' : Nonempty O := ⟨⟨(baseHomeo).symm (j, cmHarrisComplexProjection D C U x.1),
      x.property⟩⟩
    have := hO hO'
    let eI := LinearEquiv.ofBijective _
      (cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x)
    let e := eI.trans (cmHarrisBettiLatticeFrame D ρ p U x.1.2).symm
    let fmap : cmHarrisBettiCoefficientSections D C ρ p U ℓ hℓ (UO(O,j)) i.unop →ₗ[R]
        ((cmHarrisCoefficientDiagram D ρ p U ℓ hℓ).obj.obj (op i.unop)) :=
      { toFun := fun t => t.val
          (cmHarrisBettiCoefficientProjection D C ρ p U ℓ hℓ (UO(O,j)) i.unop x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f := LinearEquiv.ofBijective fmap
      (cmHarrisBettiCoefficientEvaluation_bijective D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x i)
    exact moduleReductionProjection_properties (M := ModuleCat.of R _) (N := ModuleCat.of R _)
      (L := ModuleCat.of R (harrisLattice ρ p (CompactOpenLevel.inverseOpposite U.obj))) ℓ i.unop
      (cmHarrisBettiLatticeReduce D C ρ p U ℓ hℓ (UO(O,j)) i.unop) e f
      (fun s => cmHarrisBettiLatticeReduce_apply D C ρ p U ℓ hℓ (UO(O,j)) i.unop s x)
  · have : IsEmpty (cmHarrisComplexProjection D C U ⁻¹' (UO(O, j) : Set Sh)) :=
      not_nonempty_iff.mp hU
    have : Subsingleton (cmHarrisIntegralBettiLocalSections D C ρ p U (UO(O, j) : Set Sh)) :=
      ⟨fun a b => Subtype.ext (funext fun x => isEmptyElim x)⟩
    have : Subsingleton (cmHarrisBettiCoefficientSections D C ρ p U ℓ hℓ (UO(O,j)) i.unop) := by
      refine ⟨fun a b => Subtype.ext (funext fun y => ?_)⟩
      obtain ⟨x, -⟩ := (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U ℓ hℓ
        (UO(O,j)) i.unop).surjective y
      exact isEmptyElim x
    exact ⟨fun t => ⟨0, Subsingleton.elim _ _⟩, fun s => Subsingleton.elim _ _,
      fun s _ => ⟨0, Subsingleton.elim _ _⟩⟩

include existence geometry hRigid in
/-- On an open of the complex level that is contractible when nonempty, the projections of
the integral coefficient sheaf to the torsion coefficient sheaves are the reductions modulo
the powers of `ℓ` on sections. -/
theorem cmHarrisIntegralCoefficientProjection_reduction (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) (i : ℕᵒᵖ) :
    Function.Surjective ((limit.π topSystem i).hom.app (op O)).hom ∧
      (∀ s, ((limit.π topSystem i).hom.app (op O)).hom (((ℓ : ℕ) : R) ^ i.unop • s) = 0) ∧
      ∀ s, ((limit.π topSystem i).hom.app (op O)).hom s = 0 →
        ∃ t, ((ℓ : ℕ) : R) ^ i.unop • t = s := by
  refine reduction_of_comm _ ((limit.π topSystem i).hom.app (op O)).hom
    ((cone(O)).π.app i).hom (γ(O)).toLinearEquiv ((β(O)).app i).toLinearEquiv ?_ ?_
  · intro s
    exact ConcreteCategory.congr_hom (cmHarrisTopologicalIntegralSectionsIso_proj D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
      hRigid u O i) s
  · exact reduction_pi _ _ fun j => cmHarrisBettiLatticeReduce_reduction D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U u ρ p existence geometry
      hRigid O hO j i

open Langlands.Cohomology.SiteCech in
include existence geometry hRigid in
/-- The Čech cochains of the torsion coefficient sheaves on the vertex-star cover of a finite
triangulation are the reductions modulo the powers of `ℓ` of the integral cochains. -/
def cmHarrisIntegralCochainReductionIso (T : Langlands.Topology.FiniteTriangulation Xcl)
    [T2Space Xcl] (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) :
    reductionTower ℓ ((finiteOpenCoverCochains T.vertexOpenStar hT R).obj Aint) ≅
      topSystem ⋙ finiteOpenCoverCochains T.vertexOpenStar hT R :=
  have hred (i : ℕᵒᵖ) (k : ℕ) (α : Fin (k + 1) → Fin T.vertices) :=
    cmHarrisIntegralCoefficientProjection_reduction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid
      (openTupleIntersection T.vertexOpenStar k α)
      (fun hv => (vertexStarIntersection_properties T k α hv).1) i
  finiteOpenCoverReductionTowerIso T.vertexOpenStar hT R ℓ Aint topSystem
    (limit.cone topSystem).π (fun i k _ x => (hred i k _).2.1 x) (fun i k _ => (hred i k _).1)
    (fun i k _ x hx => (hred i k _).2.2 x hx)

set_option hygiene false in
local notation "Abetti" => DiscreteProductModuleSheaf.replicatedSheaf (X := Xcl) (Y := Sh)
  baseHomeo K (cmHarrisLocalSystem D C ρ U)
set_option hygiene false in
local notation "kLam" l:max => FiniteCompletion K (l).1
set_option hygiene false in
local notation "extendR" l:max => ModuleCat.extendScalars (harrisCoefficientComponentMap K p l)
set_option hygiene false in
local notation "extendK" l:max => ModuleCat.extendScalars (algebraMap K (kLam l))

omit [LocallyConnectedSpace C.Domain] in
/-- The open induced on the Betti level by a preconnected open of the complex level is
preconnected: it is empty or homeomorphic to the given open. -/
theorem cmHarrisCoefficientComponentOpen_preconnectedSpace (O : Opens Xcl) [PreconnectedSpace O]
    (j : u.index) : PreconnectedSpace (UO(O,j)) := by
  have hpre := ‹PreconnectedSpace O›
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  exact @Langlands.Topology.preconnectedSpace_productComponentOpen _ _ _ _ _ _ _ baseHomeo O
    hpre j

omit [LocallyConnectedSpace C.Domain] in
private theorem preconnectedSpace_of_contractible (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) : PreconnectedSpace O := by
  by_cases hne : Nonempty O
  · have := hO hne
    infer_instance
  · have : IsEmpty O := not_nonempty_iff.mp hne
    exact ⟨by rw [Set.univ_eq_empty_iff.mpr this]; exact isPreconnected_empty⟩

include existence geometry hRigid in
private theorem componentOpen_integralBijective (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) (j : u.index)
    (x : cmHarrisComplexProjection D C U ⁻¹' (UO(O,j) : Set Sh)) :
    Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (UO(O,j)) x) := by
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  have := hO ⟨⟨(baseHomeo).symm (j, cmHarrisComplexProjection D C U x.1), x.property⟩⟩
  exact cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

include p existence geometry hRigid in
private theorem componentOpen_rationalBijective (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) (j : u.index)
    (x : cmHarrisComplexProjection D C U ⁻¹' (UO(O,j) : Set Sh)) :
    Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U (UO(O,j)) x) := by
  have := preconnectedSpace_of_contractible D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O hO
  have := cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U u O j
  exact (cmHarrisRationalBettiEvaluationEquiv D C ρ p U (UO(O,j)) x
    (componentOpen_integralBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O hO j x).2).bijective

include existence geometry hRigid in
/-- On an open of the complex level that is contractible when nonempty, the scalar extensions
of the integral and rational analytic sections to a completion above `p` agree. -/
def cmHarrisContractibleSectionsScalarIso (l : FinitePlacesAbove K p) (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) :
    (extendR l).obj ((Aint).obj.obj (op O)) ≃ₗ[kLam l]
      (extendK l).obj ((Abetti).obj.obj (op O)) :=
  haveI := preconnectedSpace_of_contractible D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O hO
  cmHarrisTopologicalBettiSectionsScalarIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ p U existence geometry hRigid u l O
    (cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U u O)
    (componentOpen_integralBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O hO)
    (componentOpen_rationalBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O hO)

include existence geometry hRigid in
/-- The scalar comparison of sections on contractible opens commutes with restriction. -/
theorem cmHarrisContractibleSectionsScalarIso_restrict (l : FinitePlacesAbove K p)
    {O O' : Opens Xcl} (b : O' ≤ O) (hO : Nonempty O → ContractibleSpace O)
    (hO' : Nonempty O' → ContractibleSpace O') (t : (extendR l).obj ((Aint).obj.obj (op O))) :
    cmHarrisContractibleSectionsScalarIso D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l O' hO'
        ((extendR l).map ((Aint).obj.map (homOfLE b).op) t) =
      (extendK l).map ((Abetti).obj.map (homOfLE b).op)
        (cmHarrisContractibleSectionsScalarIso D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l O hO t) := by
  have := preconnectedSpace_of_contractible D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O hO
  have := preconnectedSpace_of_contractible D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O' hO'
  exact cmHarrisTopologicalBettiSectionsScalarIso_restrict D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ p U existence geometry hRigid
    u l b
    (cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U u O)
    (cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U u O')
    (componentOpen_integralBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O hO)
    (componentOpen_rationalBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O hO)
    (componentOpen_integralBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O' hO')
    (componentOpen_rationalBijective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid O' hO') t

open Langlands.Cohomology.SiteCech in
include existence geometry hRigid in
/-- After extension of scalars to a completion above `p`, the Čech complexes of the integral
coefficient sheaf and of the replicated rational Betti sheaf on the vertex-star cover of a
finite triangulation are isomorphic. -/
def cmHarrisVertexStarScalarCochainIso (T : Langlands.Topology.FiniteTriangulation Xcl)
    [T2Space Xcl] (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) (l : FinitePlacesAbove K p) :
    ((extendR l).mapHomologicalComplex (.up ℕ)).obj
        ((finiteOpenCoverCochains T.vertexOpenStar hT R).obj Aint) ≅
      ((extendK l).mapHomologicalComplex (.up ℕ)).obj
        ((finiteOpenCoverCochains T.vertexOpenStar hT K).obj Abetti) :=
  have hO (k : ℕ) (α : Fin (k + 1) → Fin T.vertices) :
      Nonempty (openTupleIntersection T.vertexOpenStar k α) →
        ContractibleSpace (openTupleIntersection T.vertexOpenStar k α) :=
    fun hv => (vertexStarIntersection_properties T k α hv).1
  finiteOpenCoverScalarCochainIso T.vertexOpenStar hT (harrisCoefficientComponentMap K p l)
    (algebraMap K (kLam l)) Aint Abetti
    (fun k _ => cmHarrisContractibleSectionsScalarIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l _ (hO k _))
    (fun k a α x => cmHarrisContractibleSectionsScalarIso_restrict D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q U u ρ p existence geometry
      hRigid l (leOfHom (openTupleFace T.vertexOpenStar hT k a α)) (hO k _) (hO (k + 1) _) x)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
