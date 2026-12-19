import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.InversionRoots

/-! # Original block labels for successive adjacent exchanges -/

namespace Langlands.Endoscopy.GenericIntertwining

open GeneralLinear

variable {m : ℕ}

/-- A reduced sequence of adjacent exchanges, recording the exchanged pairs
in the labels of the initial block order. In a step the rightmost factor
acts first, so the tail labels pull back by the inverse of that factor. -/
inductive BlockOrder : Equiv.Perm (Fin m) → List (Fin m × Fin m) → Prop
  | nil : BlockOrder 1 []
  | step {i j : Fin m} {w : Equiv.Perm (Fin m)} {l : List (Fin m × Fin m)}
      (hij : i.val + 1 = j.val)
      (hlen : permutationInversionCount m (w * Equiv.swap i j) =
        permutationInversionCount m w + permutationInversionCount m (Equiv.swap i j))
      (tail : BlockOrder w l) :
      BlockOrder (w * Equiv.swap i j)
        ((i, j) :: l.map (permutationOnPairs (Equiv.swap i j).symm))

namespace BlockOrder

variable {w : Equiv.Perm (Fin m)} {l : List (Fin m × Fin m)}

/-- A right descent gives the first exchange of a reduced sequence. -/
theorem exists_order (w : Equiv.Perm (Fin m)) : ∃ l, BlockOrder w l := by
  generalize hn : permutationInversionCount m w = n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hw : w = 1
    · exact hw.symm ▸ ⟨[], .nil⟩
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hw
    let s := Equiv.swap i j
    have he : w * s * s = w := by simp [s, mul_assoc]
    have hcount : permutationInversionCount m (w * s) + 1 = permutationInversionCount m w :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hs : permutationInversionCount m s = 1 := permutationInversionCount_simpleReflection hij.symm
    have hlen : permutationInversionCount m (w * s * s) =
        permutationInversionCount m (w * s) + permutationInversionCount m s := by
      rw [he, hs, hcount]
    obtain ⟨tail, ht⟩ := ih _ (show permutationInversionCount m (w * s) < n by omega) (w * s) rfl
    rw [← he]
    exact ⟨_, step hij.symm hlen ht⟩

/-- Each inversion of the total permutation occurs once, in the order in
which the original blocks cross. -/
theorem enumeration (h : BlockOrder w l) :
    l.Nodup ∧ l.toFinset = permutationInversions m w := by
  induction h with
  | nil =>
    refine ⟨List.nodup_nil, ?_⟩
    ext a
    simp [mem_permutationInversions_iff]
    exact le_of_lt
  | @step i j w l hij hlen _ ih =>
    let e := permutationOnPairs (Equiv.swap i j).symm
    obtain ⟨hu, hd⟩ := permutationInversions_mul_of_length_additive w (Equiv.swap i j) hlen
    rw [permutationInversions_adjacentSwap hij, ← ih.2] at hu hd
    have hmap : (l.map e).toFinset = l.toFinset.map e.toEmbedding := by
      ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
    change _ ∧ ((i, j) :: l.map e).toFinset = _
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_, ih.1.map e.injective⟩
      intro hm
      have ht := List.mem_toFinset.mpr (show (i, j) ∈ l.map e from hm)
      rw [hmap] at ht
      exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) ht
    · rw [List.toFinset_cons, hmap, hu, Finset.singleton_union]

theorem length (h : BlockOrder w l) : l.length = permutationInversionCount m w := by
  rw [permutationInversionCount_eq_card_permutationInversions, ← h.enumeration.2,
    List.toFinset_card_of_nodup h.enumeration.1]

/-- A product in the order of the exchanges evaluates to the usual inversion
product whenever the factors commute. -/
theorem prod {A : Type*} [CommMonoid A] (h : BlockOrder w l) (C : Fin m × Fin m → A) :
    (l.map C).prod = ∏ a ∈ permutationInversions m w, C a := by
  rw [← h.enumeration.2, List.prod_toFinset _ h.enumeration.1]

/-- Transfer hypotheses indexed by inversions, for example a strict chamber
inequality, to the first exchange and to the relabelled remaining pairs. -/
theorem step_iff {i j : Fin m} (hij : i.val + 1 = j.val)
    (hlen : permutationInversionCount m (w * Equiv.swap i j) =
      permutationInversionCount m w + permutationInversionCount m (Equiv.swap i j))
    (P : Fin m × Fin m → Prop) :
    (∀ a ∈ permutationInversions m (w * Equiv.swap i j), P a) ↔
      P (i, j) ∧ ∀ a ∈ permutationInversions m w, P (permutationOnPairs (Equiv.swap i j).symm a) := by
  rw [(permutationInversions_mul_of_length_additive w (Equiv.swap i j) hlen).1,
    permutationInversions_adjacentSwap hij, Finset.singleton_union]
  simp only [Finset.forall_mem_insert, Finset.forall_mem_map, Equiv.toEmbedding_apply]

end BlockOrder
end Langlands.Endoscopy.GenericIntertwining
