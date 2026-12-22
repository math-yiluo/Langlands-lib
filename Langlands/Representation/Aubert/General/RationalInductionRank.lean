import Langlands.Representation.Aubert.General.FirstAdjointnessConsequences
import Langlands.Representation.Aubert.General.RationalAubertRank
import Langlands.Representation.Aubert.General.RationalOppositeInduction
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.RationalSupportCategoryInductionJacquetProof
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Uniform rational rank of induction from an irreducible representation -/

noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General

section
open SmoothRep
variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem simple_inclusion {A : SmoothRep.{0,u,v} ℂ G} (ha : A.HasFiniteLength)
    [Nontrivial A] : ∃ W : SmoothRep.{0,u,v} ℂ G, W.IsIrreducible ∧
      ∃ f : W.representation.IntertwiningMap A.representation, f ≠ 0 := by
  have : IsArtinian (MonoidAlgebra ℂ G) A.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp ha).2
  have : IsAtomic (Subrepresentation A.representation) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := A.representation)).isAtomic_iff.mpr
      inferInstance
  have ht : (⊤ : Subrepresentation A.representation) ≠ ⊥ := by
    obtain ⟨x,hx⟩ := exists_ne (0 : A)
    intro h
    have hx' : x ∈ (⊤ : Subrepresentation A.representation).toSubmodule := Submodule.mem_top
    rw [h] at hx'
    exact hx ((Submodule.mem_bot ℂ).mp hx')
  obtain ⟨S,hS,_⟩ := (eq_bot_or_exists_atom_le (⊤ : Subrepresentation A.representation)).resolve_left ht
  have hi : (subrepresentation A S).IsIrreducible :=
    FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom S hS
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
  have : Nontrivial (subrepresentation A S) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G)
    (subrepresentation A S).representation.asModule
  exact ⟨_,hi,hom (subtype A S),hom_ne_zero_of_injective (subtype A S) (subtype_injective A S)⟩

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] {P M U : Subgroup G}

/-- An irreducible subrepresentation detects the support of the entire
induction, by taking its Jacquet module and inducing back. -/
theorem induction_quotient_inductionJacquet
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set G))
    (hp : IsClosed (P : Set G)) (hc : Continuous d.projection)
    (hδ : IsUnimodularModulus U hu) (B : SmoothRep.{0,u,max u v} ℂ M) (hb : B.IsIrreducible)
    (hl : ((normalizedInductionFunctor d hu).obj B).HasFiniteLength) :
    ∃ W : SmoothRep.{0,u,max u v} ℂ G, W.IsIrreducible ∧
      IsQuotient ((normalizedInductionFunctor d hu).obj B) ((inductionJacquetFunctor.{u,v} d hu).obj W) := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hb
  have : Nontrivial B := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) B.representation.asModule
  have := nontrivial_normalizedInduction d hu hc B
  obtain ⟨W,hw,f,hf⟩ := simple_inclusion hl
  let q := FirstAdjointness.quotientMapOfNonzero d hu hδ W B hb f hf
  let p : (jacquetFunctor d hu).obj W ⟶ B := ofHom q.val
  have hs : Function.Surjective (hom p) := q.property
  refine ⟨W,hw,(normalizedInductionFunctor d hu).map p,?_⟩
  exact (normalizedInductionFunctor_map_isShortExact (compactOpenCofinal_of_nonarchimedean G)
    d hu hp hc (kernelι p) p ⟨subtype_injective _ _, hs, Submodule.range_subtype _⟩).2.1

end

namespace RationalPointFamily
open GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hi : IsMaximalSplitTorus i) (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

theorem rank_of_rationalAubertSupport (I : Finset (aubertRoots hG i ν))
    {X : aubertReps.{u,v} hG} (hX : rationalAubertSupport hG i ν hi hν I X) :
    rationalAubertRank hG i ν hi hν I.card X := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  intro π hπ h
  obtain ⟨J,hJ⟩ := rationalAubertSeries_exists.{u,v} hG i ν hi hν π hπ
  refine ⟨J, (aubertAssociation_card hG i ν hi I J ?_).symm, hJ⟩
  exact exists_isAssociate_of_isInSupportCategory
    (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM)
    (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
    (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
    (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hπ
    (IsInSupportCategory.of_isSubquotient hX h) (rationalAubertSeries_support hG i ν hi hν J hJ)

/-- Choose a support of a standard induction, and record the common rank
of all its irreducible subquotients. -/
def standardInductionSupport :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    ∀ (K : Finset (aubertRoots hG i ν)) (B : SmoothRep.{0,u,max (u+1) v} ℂ (levi i ν K)),
      B.IsIrreducible →
      let X := (canonicalStandardInductionFunctor.{u,max (u+1) v} hG i ν hi hν K).obj B
      { I : Finset (aubertRoots hG i ν) // rationalAubertSupport hG i ν hi hν I X ∧
        rationalAubertRank hG i ν hi hν I.card X } := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  intro K B hb
  apply Classical.choice
  have hl := canonicalStandardInduction_preservesFiniteLength.{u,max (u+1) v} hG i ν hi hν K B
    (SmoothRep.hasFiniteLength_of_isIrreducible hb)
  obtain ⟨W,hw,hq⟩ := induction_quotient_inductionJacquet.{u,max (u+1) v} (decP K) (closedU K)
    (standardParabolic_isClosed_of_standardCocharacterStatement i ν standardCocharacter hG hi hν K)
    (continuous_standard_projection i ν standardCocharacter hG hi hν K)
    (standardUnipotent_isUnimodular i ν closedU
      (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
        i ν standardCocharacter hG hi hν) K) B hb hl
  obtain ⟨I,hI⟩ := rationalAubertSeries_exists.{u,v} hG i ν hi hν W hw
  have h := rationalSupportCategoryInductionJacquet.{u,v} k G hG T i hi ν hν standardCocharacter
    standardLeviIntersection roots normCmp centCmp closedU closedM I K W
    (rationalAubertSeries_support hG i ν hi hν I hI)
  have hX := IsInSupportCategory.of_isSubquotient h (SmoothRep.IsQuotient.isSubquotient hq)
  exact ⟨⟨I,hX,rank_of_rationalAubertSupport.{u,v} hG i ν hi hν I hX⟩⟩

end RationalPointFamily
end Langlands.Aubert.General
