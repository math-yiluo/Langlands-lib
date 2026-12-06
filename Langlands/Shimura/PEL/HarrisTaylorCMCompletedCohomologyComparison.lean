import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalRationalCompletion
import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedTrivialization
import Langlands.Shimura.PEL.HarrisTaylorCMIntegralCohomologyLimit
import Langlands.Cohomology.SiteCech.FiniteOpenCoverScalarComparison
import Langlands.Cohomology.FiniteProductScalarAdjunction
import Langlands.Algebra.ExtendScalarsTensor
import Mathlib.Algebra.Category.ModuleCat.Descent

/-! # Canonical scalar extension of Harris cohomology -/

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
open Langlands.Cohomology.SiteCech
open scoped ChangeOfRings TensorProduct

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


variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "componentMap" => harrisCoefficientComponentMap K p l
set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "e" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u U
set_option hygiene false in
local notation "Aint" => cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u
set_option hygiene false in
local notation "V(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U u O j
set_option hygiene false in
local notation "CS(" O "," j ")" => cmHarrisCompletedBettiLocalSections D C ρ p U l V(O,j)

private local instance : TopologicalSpace u.index := ⊥
private local instance : DiscreteTopology u.index := ⟨rfl⟩
local instance : Finite u.index := u.finite_index
private local instance : Algebra R S := harrisCoefficientComponentAlgebra K p l
private local instance : LocallyConnectedSpace C.Domain :=
  Langlands.Shimura.CentralSimpleUnitaryData.locallyConnectedSpace_harrisDomain D C

set_option hygiene false in
local notation "Fcomp" => cmHarrisCompletedBettiSheaf D C ρ p U l
set_option hygiene false in
local notation "Acomp" => cmHarrisTopologicalCompletedBettiSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p l
set_option hygiene false in
local notation "Fbetti" => cmHarrisLocalSystem D C ρ U
set_option hygiene false in
local notation "Abetti" => replicatedSheaf (X := Xcl) (Y := Sh) e K Fbetti
set_option hygiene false in
local notation "IntIso(" O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "compIso(" O ")" => replicatedSheafSectionsIso (X := Xcl) (Y := Sh) e S Fcomp O
set_option hygiene false in
local notation "BettiIso(" O ")" => cmHarrisTopologicalRationalBettiSectionsIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ U u O
set_option hygiene false in
local notation "fI" => cmHarrisTopologicalIntegralToCompleted D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l
set_option hygiene false in
local notation "fB" => cmHarrisTopologicalRationalToCompleted D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p l
set_option hygiene false in
local notation "fQ" => cmHarrisRationalBettiSheafToCompleted D C ρ p l U
set_option hygiene false in
local notation "Q(" O ")" => cmHarrisComplexProjection D C U ⁻¹' ((O : Opens Sh) : Set Sh)
set_option hygiene false in
local notation "IL(" O ")" => cmHarrisIntegralBettiLocalSections D C ρ p U ((O : Opens Sh) : Set Sh)
set_option hygiene false in
local notation "BS(" O ")" => cmHarrisLocalSections D C ρ U ((O : Opens Sh) : Set Sh)
set_option hygiene false in
local notation "CO(" O ")" => cmHarrisCompletedBettiLocalSections D C ρ p U l (O : Opens Sh)

private theorem preconnected_of_contractible_open (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) : PreconnectedSpace O := by
  by_cases hv : Nonempty O
  · have := hO hv
    infer_instance
  · have : IsEmpty O := not_nonempty_iff.mp hv
    exact ⟨by rw [Set.univ_eq_empty_iff.mpr this]; exact isPreconnected_empty⟩

include existence geometry hRigid in
private theorem integral_eval_of_contractible_open (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) (j : u.index) (x : Q(V(O,j))) :
    Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U V(O,j) x) := by
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  have := hO ⟨⟨(e).symm (j, cmHarrisComplexProjection D C U x.1), x.property⟩⟩
  exact cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

private def integralComponent (O : Opens Sh) :
    ModuleCat.of R IL(O) ⟶ (ModuleCat.restrictScalars componentMap).obj (ModuleCat.of S CO(O)) :=
  ModuleCat.ofHom (cmHarrisIntegralBettiToCompleted D C ρ p U l O)

private def rationalComponent (O : Opens Sh) :
    ModuleCat.of K BS(O) ⟶ (ModuleCat.restrictScalars (algebraMap K S)).obj (ModuleCat.of S CO(O)) := by
  let a := cmHarrisRationalBettiToCompleted D C ρ p U l O
  letI : Module K (ModuleCat.of S CO(O)) :=
    Module.compHom (ModuleCat.of S CO(O)) (algebraMap K S)
  exact ModuleCat.ofHom
    { toFun := a
      map_add' s t := by
        apply Subtype.ext
        funext x
        exact TensorProduct.tmul_add (1 : S) (s.val x) (t.val x)
      map_smul' c t := by
        change a (c • t) = (algebraMap K S c) • a t
        apply Subtype.ext
        funext x
        change (1 : S) ⊗ₜ[K] (c • t.val x) = (algebraMap K S c) • ((1 : S) ⊗ₜ[K] t.val x)
        rw [← TensorProduct.smul_tmul c (1 : S) (t.val x), TensorProduct.smul_tmul',
          Algebra.smul_def c (1 : S)]
        rfl }

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem isIso_integralComponentAdjunct (O : Opens Sh) [PreconnectedSpace O]
    (hI : ∀ x : Q(O), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x)) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj componentMap).homEquiv _ _).symm
      (integralComponent D C U ρ p l O)) := by
  let A := ModuleCat.of R IL(O)
  let B := ModuleCat.of S CO(O)
  let adj := ModuleCat.extendRestrictScalarsAdj componentMap
  let f := integralComponent D C U ρ p l O
  let g : (ModuleCat.extendScalars componentMap).obj A ⟶ B :=
    ModuleCat.ofHom (cmHarrisIntegralBettiCompletedMap D C ρ p U l O)
  have he : (adj.homEquiv A B).symm f = g := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have hx := ConcreteCategory.congr_hom ((adj.homEquiv A B).apply_symm_apply f) x
    change (adj.homEquiv A B).symm f ((1 : S) ⊗ₜ[R,componentMap] x) = f x at hx
    rw [hx]
    change cmHarrisIntegralBettiToCompleted D C ρ p U l O x =
      cmHarrisIntegralBettiCompletedMap D C ρ p U l O ((1 : S) ⊗ₜ[R] x)
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  change IsIso ((adj.homEquiv A B).symm f)
  rw [he, ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (cmHarrisIntegralBettiCompletedMap D C ρ p U l O)
  cases isEmpty_or_nonempty Q(O) with
  | inl h =>
    have : IsEmpty Q(O) := h
    have : Subsingleton IL(O) := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    have : Subsingleton CO(O) := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  | inr h =>
    obtain ⟨x⟩ := h
    exact cmHarrisIntegralBettiCompletedMap_bijective D C ρ p U l O x (hI x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem isIso_rationalComponentAdjunct (O : Opens Sh) [PreconnectedSpace O]
    (hB : ∀ x : Q(O), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x)) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj (algebraMap K S)).homEquiv _ _).symm
      (rationalComponent D C U ρ p l O)) := by
  let A := ModuleCat.of K BS(O)
  let B := ModuleCat.of S CO(O)
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap K S)
  let f := rationalComponent D C U ρ p l O
  let eTensor := extendScalarsAlgebraIso (CommRingCat.of K) (CommRingCat.of S) A
  let g₀ : ModuleCat.of S (S ⊗[K] A) ⟶ B :=
    ModuleCat.ofHom (cmHarrisRationalBettiCompletedMap D C ρ p U l O)
  have he : (adj.homEquiv A B).symm f = eTensor.hom ≫ g₀ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have hx := ConcreteCategory.congr_hom ((adj.homEquiv A B).apply_symm_apply f) x
    change (adj.homEquiv A B).symm f ((1 : S) ⊗ₜ[K,algebraMap K S] x) = f x at hx
    rw [hx]
    change cmHarrisRationalBettiToCompleted D C ρ p U l O x =
      cmHarrisRationalBettiCompletedMap D C ρ p U l O ((1 : S) ⊗ₜ[K] x)
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  change IsIso ((adj.homEquiv A B).symm f)
  have : IsIso g₀ := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (cmHarrisRationalBettiCompletedMap D C ρ p U l O)
    cases isEmpty_or_nonempty Q(O) with
    | inl h =>
      have : IsEmpty Q(O) := h
      have : Subsingleton BS(O) := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
      have : Subsingleton CO(O) := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
      exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact cmHarrisRationalBettiCompletedMap_bijective D C ρ p U l O x (hB x)
  rw [he]
  infer_instance

private theorem isIso_integralSectionsAdjunct (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) :
    IsIso (sectionScalarExtensionMap componentMap fI O) := by
  have := preconnected_of_contractible_open D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O hO
  refine isIso_scalarAdjunct_of_finiteProduct componentMap (I := u.index)
    (M := fun j => ModuleCat.of R IL(V(O,j))) (N := fun j => ModuleCat.of S CO(V(O,j)))
    ((fI).hom.app (op O))
    (IntIso(O)).toLinearEquiv (compIso(O)).toLinearEquiv
    (fun j => integralComponent D C U ρ p l V(O,j)) ?_ ?_
  · exact cmHarrisTopologicalIntegralToCompleted_component D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l O
  · intro j
    have := cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u O j
    exact isIso_integralComponentAdjunct D C U ρ p l V(O,j)
      (integral_eval_of_contractible_open D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U u ρ p existence geometry hRigid O hO j)

include existence geometry hRigid in
private theorem isIso_rationalSectionsAdjunct (O : Opens Xcl)
    (hO : Nonempty O → ContractibleSpace O) :
    IsIso (sectionScalarExtensionMap (algebraMap K S) fB O) := by
  have := preconnected_of_contractible_open D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u O hO
  refine isIso_scalarAdjunct_of_finiteProduct (algebraMap K S) (I := u.index)
    (M := fun j => ModuleCat.of K BS(V(O,j))) (N := fun j => ModuleCat.of S CO(V(O,j)))
    ((fB).hom.app (op O))
    (BettiIso(O)).toLinearEquiv (compIso(O)).toLinearEquiv
    (fun j => rationalComponent D C U ρ p l V(O,j)) ?_ ?_
  · intro s j
    change (compIso(O)).hom ((replicatedSheafScalarMap (X := Xcl) (Y := Sh) e
      (algebraMap K S) fQ).hom.app (op O) s) j = _
    erw [replicatedSheafScalarMap_sections (X := Xcl) (Y := Sh) e]
    let b := cmHarrisLocalSystemPresheafIso D C ρ U
    let t := (replicatedSheafSectionsIso (X := Xcl) (Y := Sh) e K Fbetti O).hom s j
    change cmHarrisRationalBettiToCompleted D C ρ p U l V(O,j)
      (b.hom.app (op V(O,j)) t) =
        cmHarrisRationalBettiToCompleted D C ρ p U l V(O,j) ((BettiIso(O)).hom s j)
    rfl
  · intro j
    have := cmHarrisCoefficientComponentOpen_preconnectedSpace D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u O j
    apply isIso_rationalComponentAdjunct
    intro x
    exact (cmHarrisRationalBettiEvaluationEquiv D C ρ p U V(O,j) x
      (integral_eval_of_contractible_open D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U u ρ p existence geometry hRigid O hO j x).2).bijective

set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence
  geometry hRigid

private theorem integral_star_acyclic (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl]
    (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) :
    ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains T.vertexOpenStar hT R) Aint := by
  apply termAcyclic_vertexStars R T hT contractibleConstantSheafAcyclicity
  intro k α
  dsimp only
  intro hv
  let V := openTupleIntersection T.vertexOpenStar k α
  obtain ⟨hc, hs, _⟩ := vertexStarIntersection_properties T k α hv
  obtain ⟨y⟩ := hv
  obtain ⟨x, hx⟩ := cmHarrisCoefficientComponentOpen_exists_lift D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U u V y
  refine ⟨_, ⟨OpenDerivedEvaluation.restrictLimitConstantIso V R topSystem (fun i => ?_)⟩⟩
  exact ⟨_, ⟨(cmHarrisTopologicalCoefficientOnOpenConstantIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u V _
    ⟨x, hx⟩ i).symm⟩⟩

include existence geometry hRigid in
private theorem completed_star_acyclic {R' : Type} [CommRing R'] (φ : R' →+* S)
    (T : Langlands.Topology.FiniteTriangulation Xcl) [T2Space Xcl]
    (hT : ∀ x : Xcl, ∃ v, x ∈ T.vertexOpenStar v) :
    ComplexDerivedComparison.TermAcyclic (finiteOpenCoverCochains T.vertexOpenStar hT R')
      ((Langlands.Sheaf.RestrictScalarsSheaf.functor φ).obj Acomp) := by
  apply termAcyclic_vertexStars_of_isZero R' T hT
  intro k α hv m
  let V := openTupleIntersection T.vertexOpenStar k α
  obtain ⟨hc, hs, hp⟩ := vertexStarIntersection_properties T k α hv
  obtain ⟨y⟩ := hv
  let _ : TopologicalSpace (RingPoint ℂ ((cmHarrisComplexOverTower D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U) ℂ) :=
    schemePointTopology ℂ _ ℂ
  let j := ((e) y.1).1
  have hpre : PreconnectedSpace V := inferInstance
  have hVj : V ≤ copyOpen e j := by
    intro z hz
    change (e z).1 = j
    exact PreconnectedSpace.constant (f := fun w : V => (e w.1).1) hpre
      (continuous_fst.comp ((e).continuous.comp continuous_subtype_val))
      (x := ⟨z, hz⟩) (y := y)
  let Wo : Opens Sh := Langlands.Topology.productComponentOpen e V j
  let hW := subopenComponentHomeomorph e j V hVj
  have : ContractibleSpace Wo := hW.contractibleSpace
  have : StronglyLocallyContractibleSpace Wo := hW.isOpenEmbedding.stronglyLocallyContractibleSpace
  have : ParacompactSpace Wo := hW.paracompactSpace_iff.mpr hp
  have : PreconnectedSpace Wo := inferInstance
  have : T2Space Wo := hW.isEmbedding.t2Space
  have hI (x : Q(Wo)) :=
    (cmHarrisIntegralBettiEvaluation_bijective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u V j x).2
  let eC := cmHarrisCompletedBettiSheafRestrictionConstantIso D C ρ p U l Wo
    (fun x => cmHarrisCompletedBettiEvaluation_bijective D C ρ p U l Wo x
      (cmHarrisRationalBettiEvaluationEquiv D C ρ p U Wo x (hI x)).bijective)
  let HV := ordinaryCohomology (TopCat.of V) S (m + 1)
  let HW := ordinaryCohomology (TopCat.of Wo) S (m + 1)
  let e1 := HV.mapIso (replicatedSheafSubopenRestrictionIso e S Fcomp j V hVj)
  let e2 := (SheafCohomologyHomeomorph.ordinaryCohomologyIso
    (TopCat.isoOfHomeo (X := TopCat.of Wo) (Y := TopCat.of V) hW) S (m + 1)).app
      ((OpenDerivedEvaluation.restrict Wo S).obj Fcomp)
  let e3 := HW.mapIso eC
  have hZero : IsZero (HV.obj ((OpenDerivedEvaluation.restrict V S).obj Acomp)) :=
    (contractibleConstantSheafAcyclicity (TopCat.of Wo) S _ m).of_iso (e1 ≪≫ e2.symm ≪≫ e3)
  exact ((ModuleCat.restrictScalars φ).map_isZero hZero).of_iso
    ((cohomologyRestrictScalarsIso φ (TopCat.of V) (m + 1)).symm.app
      ((OpenDerivedEvaluation.restrict V S).obj Acomp))

set_option hygiene false in
local notation "hIcomp(" i ")" => cmHarrisTopologicalIntegralCohomologyToCompleted D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l i
set_option hygiene false in
local notation "hBcomp(" i ")" => cmHarrisTopologicalRationalCohomologyToCompleted D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U u ρ p l i

/-- The two canonical coefficient maps into the completed Betti sheaf
become isomorphisms on cohomology after extending scalars. -/
theorem cmHarrisCohomologyToCompleted_isIso (i : ℕ) :
    IsIso hIcomp(i) ∧ IsIso hBcomp(i) := by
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
  have hflatR : (componentMap).Flat := by
    change (algebraMap R S).Flat
    exact RingHom.flat_algebraMap_iff.mpr (harrisCoefficientComponent_flat K p l)
  have hflatK : (algebraMap K S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have : PreservesFiniteLimits (ModuleCat.extendScalars componentMap) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflatR
  have : PreservesFiniteLimits (ModuleCat.extendScalars (algebraMap K S)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflatK
  constructor
  · refine isIso_cohomologyScalarExtensionMap_of_finiteOpenCover T.vertexOpenStar hT
      componentMap fI i
      (integral_star_acyclic D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q U u ρ p existence geometry hRigid T hT)
      (completed_star_acyclic D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q U u ρ p existence geometry hRigid l componentMap T hT) ?_
    intro k j
    let α : Fin (k + 1) → Fin T.vertices := (Fintype.equivFin _).symm j
    exact isIso_integralSectionsAdjunct D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid l
      (openTupleIntersection T.vertexOpenStar k α)
      (contractibleSpace_openTupleIntersection_vertexStars T k α)
  · refine isIso_cohomologyScalarExtensionMap_of_finiteOpenCover T.vertexOpenStar hT
      (algebraMap K S) fB i
      (cmHarrisReplicatedBetti_termAcyclic D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U u ρ p existence geometry hRigid
        contractibleConstantSheafAcyclicity T hT)
      (completed_star_acyclic D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q U u ρ p existence geometry hRigid l (algebraMap K S) T hT) ?_
    intro k j
    let α : Fin (k + 1) → Fin T.vertices := (Fintype.equivFin _).symm j
    exact isIso_rationalSectionsAdjunct D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q U u ρ p existence geometry hRigid l
      (openTupleIntersection T.vertexOpenStar k α)
      (contractibleSpace_openTupleIntersection_vertexStars T k α)

/-- The canonical scalar extension of integral cohomology to the chosen completed
Betti coefficient field. -/
def cmHarrisTopologicalIntegralCohomologyCompletedIso (i : ℕ) :
    (ModuleCat.extendScalars componentMap).obj ((ordinaryCohomology Xcl R i).obj Aint) ≅
      (ordinaryCohomology Xcl S i).obj Acomp :=
  haveI := (cmHarrisCohomologyToCompleted_isIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l i).1
  asIso hIcomp(i)

include existence geometry hRigid in
/-- The canonical scalar extension of rational Betti cohomology on the complex
level to the chosen completed Betti coefficient field. -/
def cmHarrisTopologicalRationalCohomologyCompletedIso (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap K S)).obj ((ordinaryCohomology Xcl K i).obj Abetti) ≅
      (ordinaryCohomology Xcl S i).obj Acomp :=
  haveI := (cmHarrisCohomologyToCompleted_isIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l i).2
  asIso hBcomp(i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

