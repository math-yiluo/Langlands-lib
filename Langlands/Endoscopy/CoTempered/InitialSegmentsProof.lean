import Langlands.Endoscopy.CoTempered.InitialSegments

/-! # Exact subtraction and zero-height segments -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u
variable {W : Type u} [DecidableEq W] {φ : Multiset (W × ℕ)} {b : W}

theorem mem_initialEven : b ∈ initialEven φ ↔ (b, 1) ∈ φ ∧ Even (φ.count (b, 1)) := by
  rw [initialEven, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨(b, 1), h.1, rfl⟩), h⟩⟩

private theorem two_le (hb : b ∈ initialEven φ) : 2 ≤ φ.count (b, 1) := by
  obtain ⟨h, k, hk⟩ := mem_initialEven.mp hb
  have hp := Multiset.count_pos.mpr h
  omega

theorem initialY_top (hp : ∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d)
    (hb : b ∈ initialEven φ) : (b, 2 * initialY φ b + 1) ∈ φ ∧
      ∀ d, (b, d) ∈ φ → d ≤ 2 * initialY φ b + 1 := by
  have h := (mem_initialEven.mp hb).1
  have hn : (lengths φ b).Nonempty := ⟨1, mem_lengths.mpr h⟩
  have hm : (lengths φ b).sup id ∈ lengths φ b := by
    simpa using Finset.sup_mem_of_nonempty (f := id) hn
  have hm' := mem_lengths.mp hm
  obtain ⟨k,hk⟩ := hp b _ h hm'
  have he : 2 * initialY φ b + 1 = (lengths φ b).sup id := by unfold initialY; omega
  rw [he]
  exact ⟨hm', fun _ hd => Finset.le_sup (f := id) (mem_lengths.mpr hd)⟩

private theorem count_removed (φ : Multiset (W × ℕ)) (A : Finset W) (b : W) (d : ℕ) :
    (∑ c ∈ A, removedPair c (initialY φ c)).count (b,d) =
      if b ∈ A then (if d = 2 * initialY φ b + 1 then 1 else 0) + (if d = 1 then 1 else 0)
      else 0 := by
  rw [Multiset.count_sum']
  by_cases h : b ∈ A
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem b h]
    · simp [removedPair, Multiset.count_cons, Multiset.count_singleton]
    · intro c _ hc
      simp [removedPair, Ne.symm hc]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hbc : b ≠ c := by rintro rfl; contradiction
    simp [removedPair, hbc]

theorem initialRest_add (hp : ∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d)
    (A : Finset W) (hA : A ⊆ initialEven φ) :
    initialRest φ A + (∑ c ∈ A, removedPair c (initialY φ c)) = φ := by
  apply tsub_add_cancel_of_le
  rw [Multiset.le_iff_count]
  rintro ⟨b,d⟩
  rw [count_removed]
  by_cases hb : b ∈ A
  · have h1 := two_le (hA hb)
    have h2 := Multiset.count_pos.mpr (initialY_top hp (hA hb)).1
    rw [ite_eq_left hb]
    split_ifs with e f
    · rw [f]; exact h1
    · subst d; omega
    · subst d; omega
    · omega
  · rw [ite_eq_right hb]; omega

theorem mem_initialRest_one :
    (b, 1) ∈ initialRest φ (initialPositive φ) ↔ (b, 1) ∈ φ := by
  rw [← Multiset.count_pos, ← Multiset.count_pos, initialRest, Multiset.count_sub, count_removed]
  by_cases hb : b ∈ initialPositive φ
  · have ⟨he, hy⟩ := Finset.mem_filter.mp hb
    have ht := two_le he
    have hn : 1 ≠ 2 * initialY φ b + 1 := by omega
    rw [ite_eq_left hb, ite_eq_right hn, ite_eq_left rfl]
    omega
  · rw [ite_eq_right hb, Nat.sub_zero]

theorem initialTwists_eq (hp : ∀ b d, (b, 1) ∈ φ → (b, d) ∈ φ → Odd d) :
    initialTwists φ (initialEven φ) = initialTwists φ (initialPositive φ) := by
  have hs : initialPositive φ ⊆ initialEven φ := Finset.filter_subset _ _
  have hr : initialRest φ (initialEven φ) +
      (∑ b ∈ initialEven φ \ initialPositive φ, removedPair b (initialY φ b)) =
      initialRest φ (initialPositive φ) := by
    apply add_right_cancel (b := ∑ b ∈ initialPositive φ, removedPair b (initialY φ b))
    rw [add_assoc, Finset.sum_sdiff hs, initialRest_add hp _ hs, initialRest_add hp _ (by rfl)]
  have hm : (∑ b ∈ initialEven φ \ initialPositive φ, removedPair b (initialY φ b)).map
      zeroTwist = ∑ b ∈ initialEven φ \ initialPositive φ, shiftedPair b (initialY φ b) := by
    refine (map_sum (Multiset.mapAddMonoidHom zeroTwist)
      (fun b => removedPair b (initialY φ b)) _).trans (Finset.sum_congr rfl ?_)
    intro b hb
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hb
    have hy : initialY φ b = 0 := Nat.eq_zero_of_not_pos
      (fun h => hn (Finset.mem_filter.mpr ⟨he,h⟩))
    change (removedPair b (initialY φ b)).map zeroTwist = _
    simp [hy, removedPair, zeroTwist, shiftedPair]
  unfold initialTwists
  rw [← hr, Multiset.map_add, hm, add_assoc, Finset.sum_sdiff hs]

theorem initialSegments : InitialSegmentsStatement.{u} := by
  intro W _ φ hp
  exact ⟨fun _ hb => initialY_top hp hb, initialRest_add hp, fun _ => mem_initialRest_one,
    initialTwists_eq hp⟩

end Langlands.Endoscopy.CoTempered
