import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Multiset.Basic

/-! # Counting conjugate-dual pairs of irreducible constituents -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.DualPairs
open Multiset
open scoped Classical

variable {α : Type*} (D : α → α) (M : Multiset α)

/-- The distinct unpaired classes. -/
def residual : Finset α := M.toFinset.filter fun a => D a = a ∧ M.count a % 2 = 1

/-- The number of pairs, intended for multisets invariant under `D`. -/
def pairCount : ℕ := (M.card - (residual D M).card) / 2

/-- `L` records one member per pair, `S` the remaining fixed points. -/
def Labeling (L S : Multiset α) : Prop :=
  M = L + L.map D + S ∧ S.Nodup ∧ ∀ a ∈ S, D a = a

theorem exists_labeling (hD : Function.Involutive D) (hM : M.map D = M) :
    ∃ L S, Labeling D M L S := by
  induction M using Multiset.strongInductionOn with | _ M ih
  by_cases h : M = 0
  · exact ⟨0, 0, by simp [Labeling, h]⟩
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨T, rfl⟩ := exists_cons_of_mem ha
  rw [map_cons] at hM
  by_cases hp : D a ∈ T
  · obtain ⟨U, rfl⟩ := exists_cons_of_mem hp
    rw [map_cons, hD a, cons_swap, cons_inj_right, cons_inj_right] at hM
    obtain ⟨L,S,e,hn,hf⟩ := ih U (lt_trans (lt_cons_self _ _) (lt_cons_self _ _)) hM
    exact ⟨a ::ₘ L, S, by rw [e, map_cons, cons_add, add_cons, cons_add, cons_add], hn, hf⟩
  · have he : D a = a := by
      have hm : D a ∈ a ::ₘ T := hM ▸ mem_cons_self _ _
      exact (mem_cons.mp hm).resolve_right hp
    rw [he, cons_inj_right] at hM
    obtain ⟨L,S,e,hn,hf⟩ := ih T (lt_cons_self _ _) hM
    refine ⟨L, a ::ₘ S, by rw [e, add_cons], nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
    · intro hm
      exact hp (by rw [he,e]; exact mem_add.mpr (.inr hm))
    · intro b hb
      rcases mem_cons.mp hb with rfl | hb
      · exact he
      exact hf b hb

variable {D M} {L S : Multiset α}

theorem Labeling.residual_eq (h : Labeling D M L S) (hD : Function.Involutive D) :
    (residual D M).val = S := by
  refine Multiset.ext.mpr fun a => ?_
  have hv : a ∈ residual D M ↔ a ∈ S := by
    simp only [residual, Finset.mem_filter, mem_toFinset]
    by_cases he : D a = a
    · have hc : (L.map D).count a = L.count a := by
        simpa only [he] using count_map_eq_count' D L hD.injective a
      have eq : M.count a = L.count a + L.count a + S.count a := by
        rw [h.1, count_add, count_add, hc]
      have hs := nodup_iff_count_le_one.mp h.2.1 a
      simp only [he, true_and, ← count_pos]
      omega
    · exact iff_of_false (fun hg => he hg.2.1) fun hg => he (h.2.2 a hg)
  by_cases ha : a ∈ S
  · exact (count_eq_one_of_mem (residual D M).nodup (hv.mpr ha)).trans
      (count_eq_one_of_mem h.2.1 ha).symm
  · rw [count_eq_zero_of_notMem ha]
    exact count_eq_zero_of_notMem (mt hv.mp ha)

theorem Labeling.pairCount_eq (h : Labeling D M L S) (hD : Function.Involutive D) :
    pairCount D M = L.card := by
  unfold pairCount
  have hr : (residual D M).card = S.card := congrArg Multiset.card (h.residual_eq hD)
  rw [hr, h.1, card_add, card_add, card_map]
  omega

theorem pairCount_add (hD : Function.Involutive D) (hM : M.map D = M) (P : Multiset α) :
    pairCount D (P + P.map D + M) = P.card + pairCount D M := by
  obtain ⟨L,S,h⟩ := exists_labeling D M hD hM
  have h' : Labeling D (P + P.map D + M) (P + L) S := by
    refine ⟨?_, h.2⟩
    rw [h.1, map_add]
    ac_rfl
  rw [h'.pairCount_eq hD, h.pairCount_eq hD, card_add]

end Langlands.Endoscopy.Parameter.DualPairs
