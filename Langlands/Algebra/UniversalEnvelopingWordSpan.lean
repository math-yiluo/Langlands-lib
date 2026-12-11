import Langlands.Representation.Archimedean.LowerVermaPBW
import Langlands.Algebra.UniversalEnvelopingSymmetrization

/-! # Spanning the enveloping filtration by words in Lie generators -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.UniversalEnveloping

universe u v

variable (k : Type u) (L : Type v) [CommRing k] [LieRing L] [LieAlgebra k L]

local notation "U" => UniversalEnvelopingAlgebra k L
local notation "gen" => (UniversalEnvelopingAlgebra.ι k (L := L))

/-- Products of at most `d` Lie generators from `S`. -/
def boundedWords (S : Set L) (d : ℕ) : Set U :=
  {y | ∃ l : List L, (∀ x ∈ l, x ∈ S) ∧ l.length ≤ d ∧ word k L l = y}

theorem span_boundedWords_eq_degreeFiltration (S : Set L) (hS : Submodule.span k S = ⊤)
    (d : ℕ) : Submodule.span k (boundedWords k L S d) = degreeFiltration k L d := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, _, hl, rfl⟩
    exact degreeFiltration_mono k L hl (word_mem_degreeFiltration k L l)
  · have hOne : degreeFiltration k L 1 ≤ Submodule.span k (boundedWords k L S 1) := by
      rw [degreeFiltration_one, degreeOne]
      apply sup_le
      · rw [Submodule.one_le]
        exact Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
      · rw [← Submodule.map_top, ← hS, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨[x], by simpa using hx, by simp, by simp⟩
    induction d with
    | zero =>
      rw [degreeFiltration_zero, Submodule.one_le]
      exact Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
    | succ d ih =>
      rw [← degreeFiltration_mul]
      refine (mul_le_mul' ih hOne).trans ?_
      rw [Submodule.span_mul_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨l, hl, hld, rfl⟩, _, ⟨r, hr, hrd, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨l ++ r, ?_, ?_, Langlands.Archimedean.VermaPBW.word_append l r⟩
      · intro x hx
        exact (List.mem_append.mp hx).elim (hl x) (hr x)
      · simpa only [List.length_append] using Nat.add_le_add hld hrd

/-- Modulo words of degree at most `d`, a word of degree at most `d + 1` can be
written with a letter from `N` at the left, a letter from `K` at the right,
or with all letters from `A`. -/
theorem degreeFiltration_succ_le_boundedWords_sup_products (N A K : Set L)
    (hS : Submodule.span k (N ∪ A ∪ K) = ⊤) (d : ℕ) :
    degreeFiltration k L (d + 1) ≤
      ((degreeFiltration k L d ⊔ Submodule.span k (boundedWords k L A (d + 1))) ⊔
        Submodule.span k (gen '' N) * degreeFiltration k L d) ⊔
        degreeFiltration k L d * Submodule.span k (gen '' K) := by
  classical
  rw [← span_boundedWords_eq_degreeFiltration k L _ hS]
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, hld, rfl⟩
  have hlower {l' : List L} (hp : l.Perm l') :
      word k L l - word k L l' ∈ degreeFiltration k L d :=
    degreeFiltration_mono k L (by omega) (word_sub_word_mem_of_perm k L hp)
  by_cases hn : ∃ x ∈ l, x ∈ N
  · obtain ⟨x, hxl, hx⟩ := hn
    have hp : l.Perm (x :: l.erase x) := List.perm_cons_erase hxl
    have hlen : (l.erase x).length + 1 = l.length := hp.length_eq.symm
    have hr : word k L (l.erase x) ∈ degreeFiltration k L d :=
      degreeFiltration_mono k L (by omega) (word_mem_degreeFiltration k L _)
    have hm : word k L (x :: l.erase x) ∈
        Submodule.span k (gen '' N) * degreeFiltration k L d :=
      Submodule.mul_mem_mul (Submodule.subset_span ⟨x, hx, rfl⟩) hr
    have hdiff : word k L l - word k L (x :: l.erase x) ∈
        degreeFiltration k L d ⊔ Submodule.span k (boundedWords k L A (d + 1)) :=
      Submodule.mem_sup_left (hlower hp)
    have hjoin := Submodule.add_mem_sup hdiff hm
    rw [sub_add_cancel] at hjoin
    exact Submodule.mem_sup_left hjoin
  by_cases hk : ∃ x ∈ l, x ∈ K
  · obtain ⟨x, hxl, hx⟩ := hk
    have hp : l.Perm ((l.erase x) ++ [x]) :=
      (List.perm_cons_erase hxl).trans
        (List.perm_append_comm (l₁ := [x]) (l₂ := l.erase x))
    have hlen : (l.erase x).length + 1 = l.length := by simpa using hp.length_eq.symm
    have hr : word k L (l.erase x) ∈ degreeFiltration k L d :=
      degreeFiltration_mono k L (by omega) (word_mem_degreeFiltration k L _)
    have hm : word k L ((l.erase x) ++ [x]) ∈
        degreeFiltration k L d * Submodule.span k (gen '' K) := by
      rw [Langlands.Archimedean.VermaPBW.word_append, word_cons, word_nil, mul_one]
      exact Submodule.mul_mem_mul hr (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hdiff : word k L l - word k L ((l.erase x) ++ [x]) ∈
        (degreeFiltration k L d ⊔ Submodule.span k (boundedWords k L A (d + 1))) ⊔
          Submodule.span k (gen '' N) * degreeFiltration k L d :=
      Submodule.mem_sup_left (Submodule.mem_sup_left (hlower hp))
    have hjoin := Submodule.add_mem_sup hdiff hm
    rwa [sub_add_cancel] at hjoin
  refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span ⟨l, ?_, hld, rfl⟩)))
  intro x hx
  rcases hl x hx with (hN | hA) | hK
  · exact (hn ⟨x, hx, hN⟩).elim
  · exact hA
  · exact (hk ⟨x, hx, hK⟩).elim

end Langlands.Algebra.UniversalEnveloping
