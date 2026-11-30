import Langlands.BushnellKutzko.AffinePermutationWord
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Map

/-! # Factorization of double cosets along ascending words of affine permutations -/

open scoped Pointwise

namespace Langlands.BushnellKutzko.AffinePerm

/-- **Assembly of a factorization.** Let `0 < e`, let `m` be a homomorphism from the affine
permutations of period `e` to a group `G`, `J` a subgroup and `I`, `B` subsets of `G`. For
`i : Fin e` write `r_i = swap e i` for the adjacent exchange in `affinePerm e` and
`s_i = m(r_i)` for its image in `G`. Suppose that the images of the translations lie in `B` and
`I` and normalize `J`; and, when `2 ≤ e`, that every `s_i` lies in `B` and `I` and satisfies
`J s_i J s_i J ∩ I ⊆ J ∪ J s_i J`, and that `J m(v) J s_i J ∩ I ⊆ J m(v r_i) J` for every
`v ∈ affinePerm e` with `v i < v (i + 1)`. Then every element `y` of a double coset `J m(u) J`
has a factorization `y ∈ J p t₁ ⋯ t_k J`, with `p` the image of a translation and each `t_j`
one of the `s_i`, along which these properties hold. -/
theorem exists_factorization {G : Type*} [Group G] (J : Subgroup G) (I B : Set G) {e : ℕ}
    (he : 0 < e) (m : affinePerm e →* G)
    (hshift : ∀ a : ℤ, m (shift e a) ∈ B ∧
      J.map (MulAut.conj (m (shift e a))).toMonoidHom = J ∧ m (shift e a) ∈ I)
    (hswap : 2 ≤ e → ∀ i : Fin e, m (swap e ((i : ℕ) : ℤ)) ∈ B ∧ m (swap e ((i : ℕ) : ℤ)) ∈ I ∧
      ∀ g ∈ (J : Set G) * {m (swap e ((i : ℕ) : ℤ))} * J * {m (swap e ((i : ℕ) : ℤ))} * J,
        g ∈ I → g ∈ J ∨ g ∈ (J : Set G) * {m (swap e ((i : ℕ) : ℤ))} * J)
    (hstep : 2 ≤ e → ∀ (v : affinePerm e) (i : Fin e),
      (v : Equiv.Perm ℤ) ((i : ℕ) : ℤ) < (v : Equiv.Perm ℤ) (((i : ℕ) : ℤ) + 1) →
      ∀ g ∈ (J : Set G) * {m v} * J * {m (swap e ((i : ℕ) : ℤ))} * J, g ∈ I →
        g ∈ (J : Set G) * {m (v * swap e ((i : ℕ) : ℤ))} * J)
    (u : affinePerm e) (y : G) (hy : y ∈ (J : Set G) * {m u} * J) :
    ∃ (p : G) (l : List G), p ∈ B ∧ J.map (MulAut.conj p).toMonoidHom = J ∧ p ∈ I ∧
      (∀ s ∈ l, s ∈ B ∧ s * s = 1 ∧ s ∈ I ∧
        ∀ g ∈ (J : Set G) * {s} * J * {s} * J, g ∈ I → g ∈ J ∨ g ∈ (J : Set G) * {s} * J) ∧
      y ∈ (J : Set G) * {p * l.prod} * J ∧
      ∀ (j : ℕ) (hj : j < l.length),
        ∀ g ∈ (J : Set G) * {p * (l.take j).prod} * J * {l[j]} * J, g ∈ I →
          g ∈ (J : Set G) * {p * (l.take (j + 1)).prod} * J := by
  obtain ⟨a, l, hul, hl, hasc⟩ := exists_word he u
  have hword : ∀ l' : List (Fin e),
      m (word e a l') = m (shift e a) * (l'.map fun i : Fin e => m (swap e ((i : ℕ) : ℤ))).prod := by
    intro l'
    rw [word, map_mul, map_list_prod, List.map_map]
    rfl
  refine ⟨m (shift e a), l.map fun i : Fin e => m (swap e ((i : ℕ) : ℤ)), (hshift a).1,
    (hshift a).2.1, (hshift a).2.2, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    have he2 : 2 ≤ e := by
      rcases hl with rfl | h
      · simp at hi
      · exact h
    obtain ⟨h1, h2, h3⟩ := hswap he2 i
    refine ⟨h1, ?_, h2, h3⟩
    rw [← map_mul, swap_mul_self, map_one]
  · rw [← hword, ← hul]
    exact hy
  · intro j hj g hg hgI
    have hj' : j < l.length := by simpa using hj
    have he2 : 2 ≤ e := by
      rcases hl with rfl | h
      · simp at hj'
      · exact h
    rw [← List.map_take, ← hword, List.getElem_map] at hg
    rw [← List.map_take, ← hword, word_take_succ e a l hj']
    exact hstep he2 (word e a (l.take j)) l[j] (hasc j hj') g hg hgI

end Langlands.BushnellKutzko.AffinePerm
