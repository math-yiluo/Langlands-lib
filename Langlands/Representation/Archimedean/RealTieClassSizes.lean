import Langlands.Representation.Archimedean.RealTieClasses
import Langlands.Representation.Archimedean.RealLanglandsConstituentDominance
import Langlands.Representation.Archimedean.RealRankZeroStandardModule
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.SplitBy

/-! # Recovering the real tie-class sizes from the repeated exponent list -/

noncomputable section

open Langlands.LocalFactor.Archimedean

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealLeviSlices RealTieClasses

namespace RealTieClassSizes

private theorem exponentList_length (ds : List RealBlock) :
    (realLanglandsExponentList ds).length = realRank ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    simp only [realLanglandsExponentList, List.flatMap_cons, List.length_append,
      List.length_replicate, realRank_cons]
    rw [← ih]
    rfl

private theorem exponentList_flat {c : ℕ} (dss : Fin c → List RealBlock) :
    realLanglandsExponentList (flat dss) =
      (List.ofFn (fun i => realLanglandsExponentList (dss i))).flatten := by
  induction c with
  | zero => simp [flat, realLanglandsExponentList]
  | succ c ih =>
    rw [flat_succ, List.ofFn_succ, List.flatten_cons]
    change realLanglandsExponentList (dss 0 ++ flat (fun j : Fin c => dss j.succ)) = _
    have ha : ∀ a b : List RealBlock, realLanglandsExponentList (a ++ b) =
        realLanglandsExponentList a ++ realLanglandsExponentList b := by
      intro a b
      simp only [realLanglandsExponentList, List.flatMap_append]
    rw [ha, ih]

private theorem exponentList_mem {ds : List RealBlock} {t : ℝ} (ht : t ∈ realLanglandsExponentList ds) :
    ∃ x ∈ ds, t = realBlockExponent x := by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp ht
  exact ⟨x, hx, List.eq_of_mem_replicate he⟩

/-- Splitting the repeated exponent list at each change of value recovers the
repeated exponent list of every nonempty tie class. -/
theorem splitBy_exponentList {c : ℕ} (dss : Fin c → List RealBlock)
    (hne : ∀ i, dss i ≠ [])
    (heq : ∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y)
    (hlt : ∀ i j : Fin c, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x) :
    (realLanglandsExponentList (flat dss)).splitBy (fun a b => decide (a = b)) =
      List.ofFn (fun i => realLanglandsExponentList (dss i)) := by
  let E := fun i => realLanglandsExponentList (dss i)
  have hE (i : Fin c) : E i ≠ [] := by
    intro h
    have hr : realRank (dss i) = 0 := by
      rw [← exponentList_length]
      change (E i).length = 0
      rw [h]
      rfl
    exact hne i (RealRankZeroStandardModule.eq_nil_of_realRank_eq_zero _ hr)
  rw [exponentList_flat]
  apply List.splitBy_flatten
  · intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact hE i hi
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    rw [List.isChain_iff_getElem]
    intro k hk
    obtain ⟨x, hx, ex⟩ := exponentList_mem (List.getElem_mem (Nat.lt_of_succ_lt hk))
    obtain ⟨y, hy, ey⟩ := exponentList_mem (List.getElem_mem hk)
    simp only [decide_eq_true_eq]
    exact ex.trans ((heq i x hx y hy).trans ey.symm)
  · rw [List.isChain_ofFn]
    intro i hi
    let a : Fin c := ⟨i, Nat.lt_of_succ_lt hi⟩
    let b : Fin c := ⟨i + 1, hi⟩
    refine ⟨hE a, hE b, ?_⟩
    obtain ⟨x, hx, ex⟩ := exponentList_mem (List.getLast_mem (hE a))
    obtain ⟨y, hy, ey⟩ := exponentList_mem (List.head_mem (hE b))
    change decide ((E a).getLast (hE a) = (E b).head (hE b)) = false
    rw [ex, ey]
    exact decide_eq_false (hlt a b (Nat.lt_succ_self i) x hx y hy).ne'

/-- The class sizes of a nonempty ordered tie partition are determined by
the list of repeated real block exponents. -/
def RealTieClassSizesStatement : Prop :=
  ∀ (c d : ℕ) (ess : Fin c → List RealBlock) (dss : Fin d → List RealBlock),
    (∀ i, ess i ≠ []) → (∀ i, dss i ≠ []) →
    (∀ i, ∀ x ∈ ess i, ∀ y ∈ ess i, realBlockExponent x = realBlockExponent y) →
    (∀ i j : Fin c, i < j → ∀ x ∈ ess i, ∀ y ∈ ess j,
      realBlockExponent y < realBlockExponent x) →
    (∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y) →
    (∀ i j : Fin d, i < j → ∀ x ∈ dss i, ∀ y ∈ dss j,
      realBlockExponent y < realBlockExponent x) →
    realLanglandsExponentList (flat ess) = realLanglandsExponentList (flat dss) →
    ∃ h : c = d, ∀ i : Fin c, sz ess i = sz dss (Fin.cast h i)

theorem realTieClassSizes : RealTieClassSizesStatement := by
  intro c d ess dss hneE hneD heqE hltE heqD hltD h
  have he := splitBy_exponentList ess hneE heqE hltE
  have hd := splitBy_exponentList dss hneD heqD hltD
  rw [h] at he
  have hclasses := he.symm.trans hd
  have hs := congrArg (List.map List.length) hclasses
  simp only [List.map_ofFn] at hs
  change List.ofFn (fun i => (realLanglandsExponentList (ess i)).length) =
    List.ofFn (fun i => (realLanglandsExponentList (dss i)).length) at hs
  simp only [exponentList_length] at hs
  have hs' : List.ofFn (sz ess) = List.ofFn (sz dss) := hs
  have hc : c = d := by simpa only [List.length_ofFn] using congrArg List.length hs'
  subst d
  exact ⟨rfl, fun i => congrFun (List.ofFn_injective hs') i⟩

end RealTieClassSizes

end Langlands.Archimedean
