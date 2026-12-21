import Langlands.Representation.Aubert.General.FaceQuotient

/-! # The normalized Aubert complex as signed degrees with retained quotients -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open CategoryTheory
universe uI uG uV

namespace Langlands.SmoothRep
variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} [Fintype I] [DecidableEq I]
  (A : I → SmoothRep.{0,uG,max uI uV} ℂ G)

theorem finiteProductInclusion_proj (i : I) :
    finiteProductInclusion A i ≫ finiteProductProj A i = 𝟙 _ := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change (Pi.single i x : ∀ j, A j) i = x
  rw [Pi.single_eq_same]

theorem finiteProductInclusion_proj_ne {i j : I} (hne : i ≠ j) :
    finiteProductInclusion A i ≫ finiteProductProj A j = 0 := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change (Pi.single i x : ∀ j, A j) j = 0
  rw [Pi.single_eq_of_ne hne.symm]

theorem sum_finiteProductProj_inclusion :
    ∑ i, finiteProductProj A i ≫ finiteProductInclusion A i = 𝟙 _ := by
  apply finiteProduct_hom_ext
  intro i
  rw [Preadditive.comp_sum, Finset.sum_eq_single i, ← Category.assoc,
    finiteProductInclusion_proj, Category.id_comp, Category.comp_id]
  · intro j _ hji
    rw [← Category.assoc, finiteProductInclusion_proj_ne _ hji.symm, Limits.zero_comp]
  · simp

end Langlands.SmoothRep

namespace Langlands.Aubert.General.Complex
open SmoothRep CutComplex
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable (hP : Antitone P) (hU : Monotone U)
variable {k : ℕ}

/-- The transition on normalized terms as a natural transformation. -/
def edgeNat {s t : Finset ι} (hst : s ⊆ t) :
    inductionJacquetFunctor.{uG,max uI uV} (h s) (hc s) ⟶
    inductionJacquetFunctor.{uG,max uI uV} (h t) (hc t) where
  app A := edgeMap.{uI,uG,uV} P M U h hc hδ hP hU A hst
  naturality _ _ φ := by
    apply hom_ext'
    apply Representation.IntertwiningMap.ext
    exact (termMap_natural.{uI,uG,max uI uV} P M U h hc hδ hP hU φ hst).symm

/-- Inserting a single factor commutes with the degree functor's maps. -/
def summandInclusionNat (s : {s : Finset ι // s.card = k}) :
    inductionJacquetFunctor.{uG,max uI uV} (h s.val) (hc s.val) ⟶
    degreeFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k where
  app A := summandInclusion.{uI,uG,uV} P M U h hc A s
  naturality A B φ := by
    apply hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext t
    change (Pi.single s (termMap.{uI,uG,max uI uV} P M U h hc φ s.val x) :
      Degree P M U h hc B k) t = termMap.{uI,uG,max uI uV} P M U h hc φ t.val
        ((Pi.single s x : Degree P M U h hc A k) t)
    by_cases ht : t = s
    · subst t
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ht, Pi.single_eq_of_ne ht, map_zero]

/-- Evaluation at one summand in a degree. -/
def summandProjectionNat (s : {s : Finset ι // s.card = k}) :
    degreeFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k ⟶
    inductionJacquetFunctor.{uG,max uI uV} (h s.val) (hc s.val) where
  app A := finiteProductProj.{uG,uI,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s
  naturality A B φ := by
    apply hom_ext'
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl

/-- The actual normalized terms, differentials and terminal functors in the
format for signed face maps. -/
def signedQuotients [∀ s, CompactSpace (Induction.LeftQuotient (P s))] :
    SignedQuotients.{uI,uG,max uI uG uV}
    ι (SmoothRep.{0,uG,max uI uG uV} ℂ G) G where
  term s := inductionJacquetFunctor.{uG,max uI uV} (h s) (hc s)
  edge hst := edgeNat.{uI,uG,uV} P M U h hc hδ hP hU hst
  degree k := degreeFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k
  inc s := summandInclusionNat.{uI,uG,uV} P M U h hc hδ hP hU s
  proj s := summandProjectionNat.{uI,uG,uV} P M U h hc hδ hP hU s
  inc_proj s := by
    apply NatTrans.ext
    funext A
    exact finiteProductInclusion_proj.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A _) s
  inc_proj_ne s t hne := by
    apply NatTrans.ext
    funext A
    exact finiteProductInclusion_proj_ne.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A _) hne
  sum_proj_inc k := by
    apply NatTrans.ext
    funext A
    rw [NatTrans.app_sum]
    exact sum_finiteProductProj_inclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k)
  diff k := differentialNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k
  inc_diff s := by
    apply NatTrans.ext
    funext A
    rw [NatTrans.app_sum]
    exact summandInclusion_degreeMorphism.{uI,uG,uV} P M U h hc hδ hP hU A s
  quotient k := terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k
  π k := terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k
  surj k A := terminalProjection_surjective.{uI,uG,max uI uV} P M U h hc hδ hP hU A k
  range_eq_ker k A := by
    cases k <;> exact incomingDifferentialNat_exact.{uI,uG,max uI uV} P M U h hc hδ hP hU A _

end Langlands.Aubert.General.Complex
