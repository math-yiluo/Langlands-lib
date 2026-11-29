import Langlands.Covering.KazhdanPatterson.IntervalWeylLifts

/-! # Weyl products on two separated coordinate intervals -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (permutationInversions permutationInversionCount mem_permutationInversions_iff
  permutationInversionCount_eq_card_permutationInversions)

variable {r t s : ℕ} (a b : ℕ) (hab : a + (r + 1) ≤ b) (hb : b + (t + 1) ≤ s + 1)

private theorem extendedPermutation_inside {m n : ℕ} (I : Fin m ↪ Fin n)
    (w : Equiv.Perm (Fin m)) {i : Fin n} (hi : i ∈ Set.range I) :
    coordinatePermutationEmbedding I w i ∈ Set.range I := by
  obtain ⟨i, rfl⟩ := hi
  exact ⟨w i, (coordinatePermutationEmbedding_apply_inside I w i).symm⟩

/-- Permutations extended by the identity from two disjoint coordinate sets commute. -/
theorem coordinatePermutationEmbedding_commute {m n k : ℕ} (I : Fin m ↪ Fin k) (J : Fin n ↪ Fin k)
    (h : Disjoint (Set.range I) (Set.range J)) (w : Equiv.Perm (Fin m)) (v : Equiv.Perm (Fin n)) :
    Commute (coordinatePermutationEmbedding I w) (coordinatePermutationEmbedding J v) := by
  apply Equiv.ext
  intro i
  change coordinatePermutationEmbedding I w (coordinatePermutationEmbedding J v i) =
    coordinatePermutationEmbedding J v (coordinatePermutationEmbedding I w i)
  by_cases hi : i ∈ Set.range I
  · rw [coordinatePermutationEmbedding_apply_outside J v (fun hj => Set.disjoint_left.mp h hi hj),
      coordinatePermutationEmbedding_apply_outside J v
        (fun hj => Set.disjoint_left.mp h (extendedPermutation_inside I w hi) hj)]
  · by_cases hj : i ∈ Set.range J
    · rw [coordinatePermutationEmbedding_apply_outside I w hi,
        coordinatePermutationEmbedding_apply_outside I w
          (fun hi' => Set.disjoint_left.mp h hi' (extendedPermutation_inside J v hj))]
    · rw [coordinatePermutationEmbedding_apply_outside I w hi, coordinatePermutationEmbedding_apply_outside J v hj,
        coordinatePermutationEmbedding_apply_outside I w hi]

private theorem intervalInversion_inside {m n : ℕ} (c : ℕ) (hc : c + m ≤ n)
    (w : Equiv.Perm (Fin m)) {i j : Fin n}
    (hij : (i, j) ∈ permutationInversions n (coordinatePermutationEmbedding (intervalCoordinateEmbedding c hc) w)) :
    i ∈ Set.range (intervalCoordinateEmbedding c hc) ∧ j ∈ Set.range (intervalCoordinateEmbedding c hc) := by
  rw [intervalPermutation_inversions, Finset.mem_map] at hij
  obtain ⟨⟨k, l⟩, _, h⟩ := hij
  exact ⟨⟨k, congrArg Prod.fst h⟩, ⟨l, congrArg Prod.snd h⟩⟩

private theorem interval_range_disjoint
    (w : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (t + 1))) :
    let I : Fin (r + 1) ↪ Fin (s + 1) := intervalCoordinateEmbedding a (by omega)
    let J : Fin (t + 1) ↪ Fin (s + 1) := intervalCoordinateEmbedding b hb
    Disjoint (permutationInversions (s + 1) (coordinatePermutationEmbedding I w))
      (permutationInversions (s + 1) (coordinatePermutationEmbedding J v)) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨i, j⟩ hi hj
  have h₁ := (mem_range_intervalCoordinateEmbedding a _ i).mp (intervalInversion_inside a _ w hi).1
  have h₂ := (mem_range_intervalCoordinateEmbedding b hb i).mp (intervalInversion_inside b hb v hj).1
  omega

include hab hb in
/-- Every inversion of the product is already an inversion in one of the two intervals. -/
theorem separatedInterval_inversions (w : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (t + 1))) :
    let I : Fin (r + 1) ↪ Fin (s + 1) := intervalCoordinateEmbedding a (by omega)
    let J : Fin (t + 1) ↪ Fin (s + 1) := intervalCoordinateEmbedding b hb
    let W := coordinatePermutationEmbedding I w
    let V := coordinatePermutationEmbedding J v
    permutationInversions (s + 1) (W * V) = permutationInversions (s + 1) W ∪ permutationInversions (s + 1) V := by
  let ha : a + (r + 1) ≤ s + 1 := by omega
  let I := intervalCoordinateEmbedding a ha
  let J := intervalCoordinateEmbedding b hb
  let W := coordinatePermutationEmbedding I w
  let V := coordinatePermutationEmbedding J v
  have hI (i : Fin (s + 1)) : i ∈ Set.range I ↔ a ≤ i.val ∧ i.val < a + (r + 1) :=
    mem_range_intervalCoordinateEmbedding a ha i
  have hJ (i : Fin (s + 1)) : i ∈ Set.range J ↔ b ≤ i.val ∧ i.val < b + (t + 1) :=
    mem_range_intervalCoordinateEmbedding b hb i
  have hdis {i} (hi : i ∈ Set.range I) : i ∉ Set.range J := by
    intro hj
    have hi' := (hI i).mp hi
    have hj' := (hJ i).mp hj
    omega
  have hcompI {i} (hi : i ∈ Set.range I) : (W * V) i = W i := by
    change W (V i) = W i
    rw [coordinatePermutationEmbedding_apply_outside J v (hdis hi)]
  have hout {i} (hi : i ∉ Set.range I) : V i ∉ Set.range I := by
    by_cases h : i ∈ Set.range J
    · intro h'
      exact hdis h' (extendedPermutation_inside J v h)
    · change coordinatePermutationEmbedding J v i ∉ Set.range I
      rwa [coordinatePermutationEmbedding_apply_outside J v h]
  have hcompJ {i} (hi : i ∉ Set.range I) : (W * V) i = V i :=
    coordinatePermutationEmbedding_apply_outside I w (hout hi)
  have hpres {i : Fin (s + 1)} (hi : a + (r + 1) ≤ i.val) : a + (r + 1) ≤ (V i).val := by
    by_cases hj : i ∈ Set.range J
    · exact hab.trans ((hJ _).mp (extendedPermutation_inside J v hj)).1
    · rwa [coordinatePermutationEmbedding_apply_outside J v hj]
  change permutationInversions (s + 1) (W * V) = permutationInversions (s + 1) W ∪ permutationInversions (s + 1) V
  ext ⟨i, j⟩
  have hW : (i, j) ∈ permutationInversions (s + 1) W → i ∈ Set.range I ∧ j ∈ Set.range I :=
    intervalInversion_inside a ha w
  have hV : (i, j) ∈ permutationInversions (s + 1) V → i ∈ Set.range J ∧ j ∈ Set.range J :=
    intervalInversion_inside b hb v
  rw [Finset.mem_union]
  by_cases hi : i ∈ Set.range I <;> by_cases hj : j ∈ Set.range I
  · rw [or_iff_left (fun h => hdis hi (hV h).1)]
    simp only [mem_permutationInversions_iff, hcompI hi, hcompI hj]
  · rw [or_iff_left (fun h => hdis hi (hV h).1)]
    have hnot : (i, j) ∉ permutationInversions (s + 1) W := fun h => hj (hW h).2
    refine iff_of_false (fun h => ?_) hnot
    obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff (s + 1) (W * V) (i, j)).mp h
    have hil := ((hI i).mp hi).1
    have hju := (hI j).not.mp hj
    have hw := ((hI _).mp (extendedPermutation_inside I w hi)).2
    have hle : a + (r + 1) ≤ j.val := by change i.val < j.val at hlt; omega
    rw [hcompI hi, hcompJ hj] at hinv
    exact not_lt_of_ge ((Nat.le_of_lt hw).trans (hpres hle)) hinv
  · rw [or_iff_left (fun h => hdis hj (hV h).2)]
    have hnot : (i, j) ∉ permutationInversions (s + 1) W := fun h => hi (hW h).1
    refine iff_of_false (fun h => ?_) hnot
    obtain ⟨hlt, hinv⟩ := (mem_permutationInversions_iff (s + 1) (W * V) (i, j)).mp h
    have hju := ((hI j).mp hj).2
    have hil := (hI i).not.mp hi
    have hwl := ((hI _).mp (extendedPermutation_inside I w hj)).1
    have hlt' : i.val < a := by change i.val < j.val at hlt; omega
    have haway : i ∉ Set.range J := fun h => (not_le_of_gt (hlt'.trans_le (by omega))) ((hJ i).mp h).1
    rw [hcompJ hi, hcompI hj, coordinatePermutationEmbedding_apply_outside J v haway] at hinv
    exact not_lt_of_ge ((Nat.le_of_lt hlt').trans hwl) hinv
  · rw [or_iff_right (fun h => hi (hW h).1)]
    simp only [mem_permutationInversions_iff, hcompJ hi, hcompJ hj]

/-- The inversion length adds for permutations of separated intervals. -/
theorem separatedInterval_inversionCount (w : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (t + 1))) :
    let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
    let V := coordinatePermutationEmbedding (intervalCoordinateEmbedding b hb) v
    permutationInversionCount (s + 1) (W * V) =
      permutationInversionCount (s + 1) W + permutationInversionCount (s + 1) V := by
  simp only [permutationInversionCount_eq_card_permutationInversions]
  rw [separatedInterval_inversions a b hab hb w v, Finset.card_union_of_disjoint (interval_range_disjoint a b hab hb w v)]

/-- Concatenate the shifted reduced words on the two intervals. -/
noncomputable def separatedIntervalWeylWord (w : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (t + 1))) : List (Fin s) :=
  intervalWeylWord a (by omega) w ++ intervalWeylWord b hb v

variable {F Y : Type*} [Field F] [Group Y] {q : Y →* SpecialLinearGroup (Fin (s + 1)) F}
  (e : ℕ) (he : (e : F) ≠ 0) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center Y) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include hc hk in
/-- The normalized Weyl lift multiplies on permutations of separated intervals. -/
theorem separatedInterval_weylLift_mul (w : Equiv.Perm (Fin (r + 1))) (v : Equiv.Perm (Fin (t + 1))) :
    let L := powerMonomialLiftData e hq he
    let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a (by omega : a + (r + 1) ≤ s + 1)) w
    let V := coordinatePermutationEmbedding (intervalCoordinateEmbedding b hb) v
    L.weylLift (W * V) = L.weylLift W * L.weylLift V := by
  let ha : a + (r + 1) ≤ s + 1 := by omega
  let W := coordinatePermutationEmbedding (intervalCoordinateEmbedding a ha) w
  let V := coordinatePermutationEmbedding (intervalCoordinateEmbedding b hb) v
  let L := powerMonomialLiftData e hq he
  let l := separatedIntervalWeylWord a b hab hb w v
  have hp : (l.map simpleSwap).prod = W * V := by
    simp only [l, separatedIntervalWeylWord, List.map_append, List.prod_append, intervalWeylWord_prod, W, V]
  have hl : l.length = permutationInversionCount (s + 1) (W * V) := by
    rw [separatedInterval_inversionCount a b hab hb w v]
    simp only [l, separatedIntervalWeylWord, List.length_append, intervalWeylWord_length]
  have hbraid := powerSimpleWeyl_satisfiesBraidRelations e hq he hc hk
  change L.weylLift (W * V) = L.weylLift W * L.weylLift V
  rw [← L.simpleWeylLiftWord_eq_weylLift hbraid hp hl,
    ← L.simpleWeylLiftWord_eq_weylLift hbraid (intervalWeylWord_prod a ha w) (intervalWeylWord_length a ha w),
    ← L.simpleWeylLiftWord_eq_weylLift hbraid (intervalWeylWord_prod b hb v) (intervalWeylWord_length b hb v)]
  simp only [l, separatedIntervalWeylWord, List.map_append, List.prod_append]

end Langlands.KazhdanPatterson
