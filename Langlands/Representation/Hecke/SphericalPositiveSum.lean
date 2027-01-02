import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Tactic.LinearCombination

/-! # The sum of positive roots as a list of simple roots -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

variable {J M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [Finite J] {P : RootPairing J ℝ M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

omit [P.IsReduced] in
private theorem root_list {j : J} (hj : b.IsPos j) :
    ∃ L : List b.support, (L.map fun i => P.root i.val).sum = P.root j := by
  apply hj.induction_on_add (fun i hi => ⟨[⟨i, hi⟩], by simp⟩)
  rintro i j k hk ⟨L, hL⟩ hj
  refine ⟨⟨j, hj⟩ :: L, ?_⟩
  rw [List.map_cons, List.sum_cons, hL, hk, add_comm]

omit [P.IsReduced] in
private theorem sum_list (s : Finset J) (hs : ∀ j ∈ s, b.IsPos j) :
    ∃ L : List b.support, (L.map fun i => P.root i.val).sum = ∑ j ∈ s, P.root j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, hL⟩ := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    obtain ⟨L', hL'⟩ := root_list b (hs i (Finset.mem_insert_self _ _))
    exact ⟨L' ++ L, by rw [List.map_append, List.sum_append, hL', hL, Finset.sum_insert hi]⟩

private theorem sum_pairing (s : Finset J) (hs : ∀ j, j ∈ s ↔ b.IsPos j)
    (i : J) (hi : i ∈ b.support) : P.coroot' i (∑ j ∈ s, P.root j) = 2 := by
  classical
  let t := s.erase i
  have stable (j : J) (hj : j ∈ t) : P.reflectionPerm i j ∈ t := by
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    have hpos := (hs j).mp hj'
    refine Finset.mem_erase.mpr ⟨?_, (hs _).mpr (hpos.reflectionPerm hi hne)⟩
    intro he
    have he' : j = P.reflectionPerm i i :=
      (P.reflectionPerm_self i j).symm.trans (congrArg (P.reflectionPerm i) he)
    let := P.indexNeg
    have hn : ¬b.IsPos (-i) := (RootPairing.Base.IsPos.neg_iff_not b i).not.mpr
      (not_not.mpr (b.isPos_of_mem_support hi))
    rw [he'] at hpos
    exact hn hpos
  have hfix : P.reflection i (∑ j ∈ t, P.root j) = ∑ j ∈ t, P.root j := by
    rw [map_sum]
    exact Finset.sum_bij' (fun j _ => P.reflectionPerm i j) (fun j _ => P.reflectionPerm i j)
      stable stable (fun _ _ => P.reflectionPerm_self _ _) (fun _ _ => P.reflectionPerm_self _ _)
      (fun _ _ => (P.root_reflectionPerm _ _).symm)
  have hz : P.coroot' i (∑ j ∈ t, P.root j) = 0 := by
    rw [P.reflection_apply, sub_eq_self, smul_eq_zero] at hfix
    exact hfix.resolve_right (P.ne_zero _)
  rw [← Finset.add_sum_erase s P.root ((hs i).mpr (b.isPos_of_mem_support hi)),
    map_add, P.coroot_root_two, hz, add_zero]

/-- Use this on the dual pairing to express twice the half-sum of positive
coroots by simple coroots, with the required simple root evaluations. -/
theorem exists_simple_list : ∃ L : List b.support,
    ∀ i : b.support, P.coroot' i.val (L.map fun j => P.root j.val).sum = 2 := by
  classical
  let := Fintype.ofFinite J
  let s := Finset.univ.filter b.IsPos
  have hs (j : J) : j ∈ s ↔ b.IsPos j := by simp [s]
  obtain ⟨L, hL⟩ := sum_list b s (fun j hj => (hs j).mp hj)
  exact ⟨L, fun i => by rw [hL]; exact sum_pairing b s hs _ i.property⟩

end Langlands.Hecke.SphericalTranslation
