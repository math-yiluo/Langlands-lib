import Langlands.Group.GL.UpperBruhatFiltration

/-! # Inversion sets of length-additive products of permutations -/

namespace Langlands.GeneralLinear

variable {r : ℕ}

/-- A permutation acts on both coordinates of an ordered pair. -/
def permutationOnPairs (w : Equiv.Perm (Fin r)) : Equiv.Perm (Fin r × Fin r) :=
  w.prodCongr w

/-- In a length-additive product, the inversions of the right permutation
    and the inverse-transported inversions of the left permutation form a
    disjoint union. -/
theorem permutationInversions_mul_of_length_additive (u v : Equiv.Perm (Fin r))
    (h : permutationInversionCount r (u * v) =
      permutationInversionCount r u + permutationInversionCount r v) :
    permutationInversions r (u * v) = permutationInversions r v ∪
      (permutationInversions r u).map (permutationOnPairs v.symm).toEmbedding ∧
    Disjoint (permutationInversions r v)
      ((permutationInversions r u).map (permutationOnPairs v.symm).toEmbedding) := by
  let I := permutationInversions r u
  let J := permutationInversions r v
  let f := permutationOnPairs v.symm
  let f' := (Equiv.prodComm (Fin r) (Fin r)).trans f
  let keepsOrder (p : Fin r × Fin r) : Prop := v.symm p.1 < v.symm p.2
  let A := (I.filter keepsOrder).map f.toEmbedding
  let B := (I.filter fun p => ¬keepsOrder p).map f'.toEmbedding
  have hA (p : Fin r × Fin r) : p ∈ A ↔ p.1 < p.2 ∧ v p.1 < v p.2 ∧ u (v p.2) < u (v p.1) := by
    change p ∈ (I.filter keepsOrder).map f.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Finset.mem_filter, mem_permutationInversions_iff]
    change (v p.1 < v p.2 ∧ u (v p.2) < u (v p.1)) ∧
      v.symm (v p.1) < v.symm (v p.2) ↔ _
    rw [v.symm_apply_apply, v.symm_apply_apply]
    tauto
  have hB (p : Fin r × Fin r) : p ∈ B ↔ p.1 < p.2 ∧ v p.2 < v p.1 ∧ u (v p.1) < u (v p.2) := by
    change p ∈ (I.filter fun q => ¬keepsOrder q).map f'.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Finset.mem_filter, mem_permutationInversions_iff]
    change (v p.2 < v p.1 ∧ u (v p.1) < u (v p.2)) ∧
      ¬v.symm (v p.2) < v.symm (v p.1) ↔ _
    rw [v.symm_apply_apply, v.symm_apply_apply]
    have he : v p.2 < v p.1 → p.1 ≠ p.2 := fun hh hp => hh.ne (congrArg v hp).symm
    omega
  have hBJ : B ⊆ J := by
    intro p hp
    exact (mem_permutationInversions_iff r v p).mpr ⟨((hB p).mp hp).1, ((hB p).mp hp).2.1⟩
  have hd : Disjoint J A := Finset.disjoint_left.mpr fun p hp ha =>
    (not_lt_of_gt ((hA p).mp ha).2.1) ((mem_permutationInversions_iff r v p).mp hp).2
  have hprod : permutationInversions r (u * v) = (J \ B) ∪ A := by
    ext p
    rw [Finset.mem_union, Finset.mem_sdiff, hA, hB,
      mem_permutationInversions_iff, mem_permutationInversions_iff]
    change p.1 < p.2 ∧ u (v p.2) < u (v p.1) ↔ _
    by_cases hp : p.1 = p.2
    · simp [hp]
    · have h₁ := v.injective.ne hp
      have h₂ := u.injective.ne h₁
      omega
  have hsum : A.card + B.card = I.card := by
    change ((I.filter keepsOrder).map f.toEmbedding).card +
      ((I.filter fun p => ¬keepsOrder p).map f'.toEmbedding).card = I.card
    rw [Finset.card_map, Finset.card_map, Finset.card_filter_add_card_filter_not]
  have hj : (J \ B).card + B.card = J.card := Finset.card_sdiff_add_card_eq_card hBJ
  have hp : (J \ B).card + A.card = I.card + J.card := by
    rw [← Finset.card_union_of_disjoint (hd.mono_left Finset.sdiff_subset), ← hprod]
    simpa only [permutationInversionCount_eq_card_permutationInversions] using h
  have hb : B = ∅ := Finset.card_eq_zero.mp (by omega)
  have hAf : A = I.map f.toEmbedding := by
    change (I.filter keepsOrder).map f.toEmbedding = I.map f.toEmbedding
    congr 1
    apply Finset.filter_eq_self.mpr
    intro p hp
    by_contra hneg
    have hb' : f' p ∈ B := Finset.mem_map.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hneg⟩, rfl⟩
    rw [hb] at hb'
    exact Finset.notMem_empty _ hb'
  exact ⟨by rw [hprod, hb, Finset.sdiff_empty, hAf], hAf ▸ hd⟩

variable {A : Type*} [CommMonoid A]

/-- Products over inversions split into the two Weyl factors when the
    lengths add. -/
theorem prod_permutationInversions_mul_of_length_additive (u v : Equiv.Perm (Fin r))
    (h : permutationInversionCount r (u * v) =
      permutationInversionCount r u + permutationInversionCount r v)
    (f : Fin r × Fin r → A) :
    (∏ p ∈ permutationInversions r (u * v), f p) =
      (∏ p ∈ permutationInversions r v, f p) *
        (∏ p ∈ permutationInversions r u, f (permutationOnPairs v.symm p)) := by
  obtain ⟨he, hd⟩ := permutationInversions_mul_of_length_additive u v h
  rw [he, Finset.prod_union hd, Finset.prod_map]
  rfl

end Langlands.GeneralLinear
