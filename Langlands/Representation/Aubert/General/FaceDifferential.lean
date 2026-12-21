import Langlands.Representation.Aubert.General.FaceOrientation
import Langlands.Representation.Aubert.General.TerminalTranspose

/-! # Outgoing edges of the signed cut differential -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory Finset
universe uI uG uV

namespace Langlands.Aubert.CutComplex
variable {ι : Type uI} [LinearOrder ι] [Fintype ι] {k : ℕ}

/-- One outgoing edge, indexed by a cut outside the current set. -/
def nextIndex (s : {s : Finset ι // s.card = k}) (i : ↥(univ \ s.val)) :
    {t : Finset ι // t.card = k+1} :=
  ⟨insert i.val s.val, (card_insert_of_notMem (mem_sdiff.mp i.property).2).trans
    (congrArg (· + 1) s.property)⟩

namespace Diagram
variable (D : Diagram.{uI,uV} ι) (s : {s : Finset ι // s.card = k}) (x : D.Obj s.val)

omit [Fintype ι] in
private theorem step_single_zero (t : {t : Finset ι // t.card = k+1}) (i : ι)
    (hne : i ∈ t.val → t.val.erase i ≠ s.val) :
    D.step i (D.extend k (Pi.single s x)) t.val = 0 := by
  by_cases hi : i ∈ t.val
  · have hc : (t.val.erase i).card = k := Nat.succ.inj ((card_erase_add_one hi).trans t.property)
    have hs : (⟨t.val.erase i, hc⟩ : {s : Finset ι // s.card = k}) ≠ s :=
      fun e => hne hi (congrArg Subtype.val e)
    simp only [step_apply, hi, ↓reduceIte, extend_apply, hc, ↓reduceDIte,
      Pi.single_eq_of_ne hs, map_zero, smul_zero]
  · simp only [step_apply, hi, ↓reduceIte]

omit [Fintype ι] in
private theorem step_single_val (t : {t : Finset ι // t.card = k+1}) (i : ι)
    (hi : i ∈ t.val) (he : t.val.erase i = s.val) (hst : s.val ⊆ t.val) :
    D.step i (D.extend k (Pi.single s x)) t.val = sign t.val i • D.map hst x := by
  have hc : (t.val.erase i).card = k := Nat.succ.inj ((card_erase_add_one hi).trans t.property)
  have hs : (⟨t.val.erase i, hc⟩ : {s : Finset ι // s.card = k}) = s := Subtype.ext he
  subst s
  simp only [step_apply, hi, ↓reduceIte, extend_apply, hc, ↓reduceDIte, Pi.single_eq_same]

theorem degreeDifferential_single :
    D.degreeDifferential k (Pi.single s x) = ∑ i : ↥(univ \ s.val),
      sign (insert i.val s.val) i.val • (Pi.single (nextIndex s i)
        (D.map (subset_insert i.val s.val) x) : D.Degree (k+1)) := by
  funext t
  change D.differential (D.extend k (Pi.single s x)) t.val = _
  simp only [differential_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_subset (subset_univ (univ \ s.val)), ← Finset.sum_coe_sort]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t = nextIndex s i
    · subst t
      rw [Pi.single_eq_same]
      exact D.step_single_val s x (nextIndex s i) i.val (mem_insert_self _ _)
        (erase_insert (mem_sdiff.mp i.property).2) (subset_insert _ _)
    · rw [Pi.single_eq_of_ne ht, smul_zero]
      apply D.step_single_zero s x t
      intro hi he
      exact ht (Subtype.ext ((insert_erase hi).symm.trans (congrArg (insert i.val) he)))
  · intro i hi h
    apply D.step_single_zero s x t
    intro _ he
    exact h (mem_sdiff.mpr ⟨hi, he ▸ notMem_erase i t.val⟩)

end Diagram
end Langlands.Aubert.CutComplex

namespace Langlands.Aubert.General.Complex
open SmoothRep Induction CutComplex
variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable (hP : Antitone P) (hU : Monotone U)
variable [∀ s, CompactSpace (LeftQuotient (P s))]
variable (A : SmoothRep.{0,uG,max uI uG uV} ℂ G) {k : ℕ}

/-- Inclusion at a cut set of the indicated cardinality. -/
abbrev summandInclusion (s : {s : Finset ι // s.card = k}) :
    (inductionJacquetFunctor.{uG,max uI uV} (h s.val) (hc s.val)).obj A ⟶
    degreeObject.{uI,uG,max uI uV} P M U h hc A k :=
  finiteProductInclusion.{uI,uG,max uG uV} (summands.{uI,uG,uV} P M U h hc A k) s

/-- The transition as a morphism of smooth representations. -/
abbrev edgeMap {s t : Finset ι} (hst : s ⊆ t) :
    (inductionJacquetFunctor.{uG,max uI uV} (h s) (hc s)).obj A ⟶
    (inductionJacquetFunctor.{uG,max uI uV} (h t) (hc t)).obj A :=
  ofHom (transition.{uI,uG,max uI uV} P M U h hc hδ hP hU A hst)

theorem summandInclusion_degreeMorphism (s : {s : Finset ι // s.card = k}) :
    summandInclusion.{uI,uG,uV} P M U h hc A s ≫
      degreeMorphism.{uI,uG,max uI uV} P M U h hc hδ hP hU A k =
    ∑ i : ↥(univ \ s.val), sign (insert i.val s.val) i.val •
      (edgeMap.{uI,uG,uV} P M U h hc hδ hP hU A (subset_insert i.val s.val) ≫
        summandInclusion.{uI,uG,uV} P M U h hc A (nextIndex s i)) := by
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  let L : (summands.{uI,uG,uV} P M U h hc A k s ⟶
      degreeObject.{uI,uG,max uI uV} P M U h hc A (k+1)) →+
      degreeObject.{uI,uG,max uI uV} P M U h hc A (k+1) :=
    { toFun := fun f => hom f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ((diagram.{uI,uG,max uI uV} P M U h hc hδ hP hU A).degreeDifferential_single s x).trans ?_
  exact (map_sum L (fun i : ↥(univ \ s.val) => sign (insert i.val s.val) i.val •
      (edgeMap.{uI,uG,uV} P M U h hc hδ hP hU A (subset_insert i.val s.val) ≫
        summandInclusion.{uI,uG,uV} P M U h hc A (nextIndex s i))) univ).symm

end Langlands.Aubert.General.Complex
