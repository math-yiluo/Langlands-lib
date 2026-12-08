import Langlands.Group.GL.PermutationInversionComposition

/-! # Cancellation of reversed pairs in products over permutation inversions -/

namespace Langlands.GeneralLinear

variable {r : ℕ}

private theorem permutationInversions_mul_partition (u v : Equiv.Perm (Fin r)) :
    let I := permutationInversions r u
    let J := permutationInversions r v
    let f := permutationOnPairs v.symm
    let f' := (Equiv.prodComm (Fin r) (Fin r)).trans f
    let keepsOrder (p : Fin r × Fin r) : Prop := v.symm p.1 < v.symm p.2
    let A := (I.filter keepsOrder).map f.toEmbedding
    let B := (I.filter fun p => ¬keepsOrder p).map f'.toEmbedding
    B ⊆ J ∧ Disjoint J A ∧ permutationInversions r (u * v) = (J \ B) ∪ A ∧
      ∀ p : Fin r × Fin r, p ∈ B ↔
        p.1 < p.2 ∧ v p.2 < v p.1 ∧ u (v p.1) < u (v p.2) := by
  intro I J f f' keepsOrder A B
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
  exact ⟨hBJ, hd, hprod, hB⟩

variable {A : Type*} [CommMonoid A]

/-- Products of factors over inversions compose if the two factors for each
cancelled inversion multiply to one. -/
theorem prod_permutationInversions_mul_of_cancelled_pairs (u v : Equiv.Perm (Fin r))
    (g : Fin r × Fin r → A)
    (hg : ∀ i j : Fin r, i < j → v j < v i → u (v i) < u (v j) →
      g (i, j) * g (j, i) = 1) :
    (∏ p ∈ permutationInversions r (u * v), g p) =
      (∏ p ∈ permutationInversions r v, g p) *
        (∏ p ∈ permutationInversions r u, g (permutationOnPairs v.symm p)) := by
  let I := permutationInversions r u
  let J := permutationInversions r v
  let f := permutationOnPairs v.symm
  let f' := (Equiv.prodComm (Fin r) (Fin r)).trans f
  let keepsOrder (p : Fin r × Fin r) : Prop := v.symm p.1 < v.symm p.2
  let A := (I.filter keepsOrder).map f.toEmbedding
  let B := (I.filter fun p => ¬keepsOrder p).map f'.toEmbedding
  have hpart : B ⊆ J ∧ Disjoint J A ∧ permutationInversions r (u * v) = (J \ B) ∪ A ∧
      ∀ p : Fin r × Fin r, p ∈ B ↔
        p.1 < p.2 ∧ v p.2 < v p.1 ∧ u (v p.1) < u (v p.2) :=
    permutationInversions_mul_partition u v
  obtain ⟨hBJ, hd, hprod, hB⟩ := hpart
  have hf : (∏ p ∈ A, g p) * (∏ p ∈ B, g p.swap) = ∏ p ∈ I, g (f p) := by
    rw [Finset.prod_map, Finset.prod_map]
    exact Finset.prod_filter_mul_prod_filter_not I keepsOrder (fun p => g (f p))
  have hcancel : (∏ p ∈ B, g p) * (∏ p ∈ B, g p.swap) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hij, hv, hu⟩ := (hB p).mp hp
    exact hg p.1 p.2 hij hv hu
  rw [hprod, Finset.prod_union (hd.mono_left Finset.sdiff_subset)]
  change _ = (∏ p ∈ J, g p) * ∏ p ∈ I, g (f p)
  rw [← hf, ← Finset.prod_sdiff hBJ]
  calc
    _ = ((∏ p ∈ J \ B, g p) * (∏ p ∈ A, g p)) * 1 := (mul_one _).symm
    _ = _ := by rw [← hcancel]; ac_rfl

end Langlands.GeneralLinear
