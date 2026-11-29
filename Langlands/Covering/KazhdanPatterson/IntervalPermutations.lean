import Langlands.Covering.KazhdanPatterson.CoordinateEmbedding
import Langlands.Covering.KazhdanPatterson.WeylWordIndependence

/-! # Length preservation for permutations supported on a coordinate interval -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions permutationInversionCount mem_permutationInversions_iff
  permutationInversionCount_eq_card_permutationInversions)

variable {m n : ℕ} (f : Fin m ↪ Fin n)

/-- Extend permutations of the chosen coordinates by fixing their complement. -/
noncomputable def coordinatePermutationEmbedding : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n) :=
  (coordinateSumEquiv f).permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp ((MonoidHom.id _).prod 1))

private theorem coordinatePermutationEmbedding_apply_aux (w : Equiv.Perm (Fin m))
    (i : Fin m ⊕ ((Set.range f)ᶜ : Set (Fin n))) :
    coordinatePermutationEmbedding f w (coordinateSumEquiv f i) =
      coordinateSumEquiv f (i.map w id) := by
  change (coordinateSumEquiv f).permCongr (Equiv.Perm.sumCongr w 1) (coordinateSumEquiv f i) = _
  simp [Equiv.permCongr_apply]

@[simp]
theorem coordinatePermutationEmbedding_apply_inside (w : Equiv.Perm (Fin m)) (i : Fin m) :
    coordinatePermutationEmbedding f w (f i) = f (w i) :=
  coordinatePermutationEmbedding_apply_aux f w (Sum.inl i)

theorem coordinatePermutationEmbedding_apply_outside (w : Equiv.Perm (Fin m)) {i : Fin n}
    (hi : i ∉ Set.range f) : coordinatePermutationEmbedding f w i = i :=
  coordinatePermutationEmbedding_apply_aux f w (Sum.inr ⟨i, hi⟩)

@[simp]
theorem coordinatePermutationEmbedding_swap (i j : Fin m) :
    coordinatePermutationEmbedding f (Equiv.swap i j) = Equiv.swap (f i) (f j) := by
  ext k
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    rw [coordinatePermutationEmbedding_apply_inside]
    simp only [Equiv.swap_apply_def, f.injective.eq_iff]
    split_ifs <;> rfl
  · rw [coordinatePermutationEmbedding_apply_outside f _ hk, Equiv.swap_apply_of_ne_of_ne]
    · exact fun he => hk ⟨i, he.symm⟩
    · exact fun he => hk ⟨j, he.symm⟩

/-- Insert the coordinates starting at offset `a` with no gaps. -/
def intervalCoordinateEmbedding (a : ℕ) (h : a + m ≤ n) : Fin m ↪ Fin n where
  toFun i := ⟨a + i, by have := i.isLt; omega⟩
  inj' i j he := Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

@[simp]
theorem intervalCoordinateEmbedding_val (a : ℕ) (h : a + m ≤ n) (i : Fin m) :
    (intervalCoordinateEmbedding a h i).val = a + i := rfl

theorem intervalCoordinateEmbedding_strictMono (a : ℕ) (h : a + m ≤ n) :
    StrictMono (intervalCoordinateEmbedding a h) := by
  intro i j hij
  exact Nat.add_lt_add_left hij a

/-- The image is precisely the half-open interval of the inserted coordinates. -/
theorem mem_range_intervalCoordinateEmbedding (a : ℕ) (h : a + m ≤ n) (i : Fin n) :
    i ∈ Set.range (intervalCoordinateEmbedding a h) ↔ a ≤ i.val ∧ i.val < a + m := by
  constructor
  · rintro ⟨j, rfl⟩
    simpa only [intervalCoordinateEmbedding_val] using
      ⟨Nat.le_add_right a j.val, Nat.add_lt_add_left j.isLt a⟩
  · rintro ⟨hl, hu⟩
    refine ⟨⟨i.val - a, by omega⟩, Fin.ext ?_⟩
    change a + (i.val - a) = i.val
    exact Nat.add_sub_of_le hl

private theorem intervalPermutation_inversion_inside (a : ℕ) (h : a + m ≤ n)
    (w : Equiv.Perm (Fin m)) {i j : Fin n} (hij : i < j)
    (hw : coordinatePermutationEmbedding (intervalCoordinateEmbedding a h) w j <
      coordinatePermutationEmbedding (intervalCoordinateEmbedding a h) w i) :
    i ∈ Set.range (intervalCoordinateEmbedding a h) ∧ j ∈ Set.range (intervalCoordinateEmbedding a h) := by
  let I := intervalCoordinateEmbedding a h
  let W := coordinatePermutationEmbedding I w
  change i ∈ Set.range I ∧ j ∈ Set.range I
  change W j < W i at hw
  by_cases hi : i ∈ Set.range I <;> by_cases hj : j ∈ Set.range I
  · exact ⟨hi, hj⟩
  · rw [coordinatePermutationEmbedding_apply_outside I w hj] at hw
    obtain ⟨i, rfl⟩ := hi
    rw [coordinatePermutationEmbedding_apply_inside] at hw
    have hji := (mem_range_intervalCoordinateEmbedding a h j).not.mp hj
    change a + i.val < j.val at hij
    change j.val < a + (w i).val at hw
    have hb := (w i).isLt
    omega
  · rw [coordinatePermutationEmbedding_apply_outside I w hi] at hw
    obtain ⟨j, rfl⟩ := hj
    rw [coordinatePermutationEmbedding_apply_inside] at hw
    have hij' := (mem_range_intervalCoordinateEmbedding a h i).not.mp hi
    change i.val < a + j.val at hij
    change a + (w j).val < i.val at hw
    have hb := j.isLt
    omega
  · rw [coordinatePermutationEmbedding_apply_outside I w hi,
      coordinatePermutationEmbedding_apply_outside I w hj] at hw
    exact (not_lt_of_ge hij.le hw).elim

/-- The inversions of an interval permutation are exactly the embedded original inversions. -/
theorem intervalPermutation_inversions (a : ℕ) (h : a + m ≤ n) (w : Equiv.Perm (Fin m)) :
    permutationInversions n (coordinatePermutationEmbedding (intervalCoordinateEmbedding a h) w) =
      (permutationInversions m w).map
        ((intervalCoordinateEmbedding a h).prodMap (intervalCoordinateEmbedding a h)) := by
  let I := intervalCoordinateEmbedding a h
  let W := coordinatePermutationEmbedding I w
  have hI := intervalCoordinateEmbedding_strictMono a h
  ext ⟨i, j⟩
  change (i, j) ∈ permutationInversions n W ↔ _
  simp only [mem_permutationInversions_iff, Finset.mem_map]
  constructor
  · rintro ⟨hij, hw⟩
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := intervalPermutation_inversion_inside a h w hij hw
    rw [show W (I j) = I (w j) from coordinatePermutationEmbedding_apply_inside I w j,
      show W (I i) = I (w i) from coordinatePermutationEmbedding_apply_inside I w i] at hw
    exact ⟨(i, j), ⟨hI.lt_iff_lt.mp hij, hI.lt_iff_lt.mp hw⟩, rfl⟩
  · rintro ⟨⟨i, j⟩, hij, he⟩
    change (I i, I j) = _ at he
    cases he
    exact ⟨hI hij.1, (coordinatePermutationEmbedding_apply_inside I w j).symm ▸
      (coordinatePermutationEmbedding_apply_inside I w i).symm ▸ hI hij.2⟩

/-- Weyl length is preserved by an interval embedding. -/
theorem intervalPermutation_inversionCount (a : ℕ) (h : a + m ≤ n) (w : Equiv.Perm (Fin m)) :
    permutationInversionCount n (coordinatePermutationEmbedding (intervalCoordinateEmbedding a h) w) =
      permutationInversionCount m w := by
  rw [permutationInversionCount_eq_card_permutationInversions,
    permutationInversionCount_eq_card_permutationInversions, intervalPermutation_inversions, Finset.card_map]

end Langlands.KazhdanPatterson
