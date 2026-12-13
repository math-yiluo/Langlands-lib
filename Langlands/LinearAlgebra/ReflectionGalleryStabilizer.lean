import Langlands.LinearAlgebra.FiniteHyperplaneChamberGallery

/-! # Regular stabilizers for actions by reflections -/

set_option autoImplicit false

namespace Langlands.LinearAlgebra.FiniteHyperplaneSegment

variable {ι W V : Type*} [Group W] [AddCommGroup V] [Module ℝ V] [MulAction W V]
  (f : ι → Module.Dual ℝ V) (r : ι → W)

/-- The actions of the generating involutions on a finite arrangement.
The indexing can repeat a hyperplane. Each group element pulls the forms
back to forms in the family and conjugates their involutions accordingly. -/
structure ReflectionArrangement : Prop where
  inv : ∀ i, r i * r i = 1
  neg : ∀ i x, f i (r i • x) = -f i x
  fix : ∀ i j x, f i x = 0 → f j (r i • x) = f j x
  prop : ∀ i j (c : ℝ), c ≠ 0 → f j = c • f i → r i = r j
  pull : ∀ (w : W) i, ∃ j, (∀ x, f i (w • x) = f j x) ∧ r i * w = w * r j

namespace ReflectionArrangement

private def Simple (x : V) (i : ι) : Prop :=
  ∀ j, r j ≠ r i → 0 < f j x * f j (r i • x)

private inductive Word (x : V) : ℕ → W → Prop
  | nil : Word x 0 1
  | cons {n : ℕ} {w : W} (i : ι) : Simple f r x i → Word x n w → Word x (n+1) (r i * w)

variable {f r} {x y z : V} {n m : ℕ} {w v : W}

private theorem Word.mul (hw : Word f r x n w) (hv : Word f r x m v) :
    Word f r x (m + n) (w * v) := by
  induction hw with
  | nil => simpa using hv
  | cons i hi _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact .cons i hi ih

private theorem same_sign {a b c : ℝ} (ha : 0 < a * c) (hb : 0 < b * c) : 0 < a * b := by
  rcases mul_pos_iff.mp ha with h|h <;> rcases mul_pos_iff.mp hb with k|k
  · exact mul_pos h.1 k.1
  · exact (not_lt_of_ge h.2.le k.2).elim
  · exact (not_lt_of_ge k.2.le h.2).elim
  · exact mul_pos_of_neg_of_neg h.1 k.1

variable (A : ReflectionArrangement f r)

include A

private theorem Word.inv (hw : Word f r x n w) : Word f r x n w⁻¹ := by
  induction hw with
  | nil => simpa using (Word.nil (f := f) (r := r) (x := x))
  | @cons n w i hi _ ih =>
    have h := ih.mul (Word.cons i hi .nil)
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (A.inv i)]
    simpa [add_comm] using h

private theorem same_smul (v : W) (h : SameChamber f x y) :
    SameChamber f (v • x) (v • y) := by
  intro i
  obtain ⟨j, hj, _⟩ := A.pull v i
  rw [hj, hj]
  exact h j

private theorem adjacent {i : ι} (h : WallAdjacent f (fun _ => False) y z)
    (hi : f i y * f i z < 0) :
    SameChamber f (r i • y) z ∧ Simple f r y i := by
  obtain ⟨hy, _, a, _, ho, hp, he, _⟩ := h
  have hai : f i a = 0 := by
    by_contra hn
    obtain ⟨h₁,h₂⟩ := hp i hn
    exact (not_lt_of_gt (same_sign h₁ h₂)) hi
  have hpos (j : ι) (hj : f j a ≠ 0) : 0 < f j (r i • y) * f j a := by
    obtain ⟨k, hk, _⟩ := A.pull (r i) j
    have heq : f k a = f j a := (hk a).symm.trans (A.fix i j a hai)
    rw [hk, ← heq]
    exact (hp k (heq ▸ hj)).1
  constructor
  · intro j
    by_cases hj : f j a = 0
    · obtain ⟨c, hc, h⟩ := he i j hai hj
      rw [A.prop i j c hc h, A.neg, neg_mul]
      exact neg_pos.mpr (ho j hj)
    · exact same_sign (hpos j hj) (hp j hj).2
  · intro j hj
    have hja : f j a ≠ 0 := by
      intro hja
      obtain ⟨c,hc,h⟩ := he j i hja hai
      exact hj (A.prop j i c hc h)
    exact same_sign (hp j hja).1 (hpos j hja)

private theorem step_word (hw : Word f r x n w) (hc : SameChamber f (w • x) y)
    {i : ι} (hi : Simple f r y i) : Word f r x (n + 1) (r i * w) := by
  obtain ⟨j, _, hj⟩ := A.pull w i
  have hs : Simple f r x j := by
    intro k hk
    obtain ⟨l, hl, he⟩ := A.pull w⁻¹ k
    have hlw (v : V) : f l (w • v) = f k v := by rw [← hl, inv_smul_smul]
    have hne : r l ≠ r i := by
      intro h
      rw [h] at he
      apply hk
      calc
        r k = r k * w⁻¹ * w := (inv_mul_cancel_right _ _).symm
        _ = r j := by rw [he, mul_assoc, hj, inv_mul_cancel_left]
    have hs := A.same_smul (r i) hc
    have hsign := same_sign (hc l) (by rw [mul_comm]; exact hi l hne)
    rw [← hlw x, ← hlw (r j • x), ← mul_smul, ← hj, mul_smul]
    exact same_sign hsign (hs l)
  rw [hj]
  simpa [add_comm] using hw.mul (Word.cons j hs .nil)

private theorem generator_word [Finite ι] (hx : Regular f x) (i : ι) :
    ∃ n, Word f r x n (r i) := by
  have hr : Regular f (r i • x) := by
    intro j
    obtain ⟨k, hk, _⟩ := A.pull (r i) j
    rw [hk]; exact hx k
  have hstep := reflTransGen_chamberStep f (fun _ => False) hx hr (by simp)
  suffices ∀ z, Relation.ReflTransGen (ChamberStep f (fun _ => False)) x z →
      (∃ n, Word f r x n (r i)) ∨
        ((∃ n w, Word f r x n w ∧ SameChamber f (w • x) z) ∧ 0 < f i x * f i z) by
    rcases this _ hstep with h|⟨_,h⟩
    · exact h
    · rw [A.neg, mul_neg] at h
      exact (not_lt_of_ge (neg_nonpos.mpr (mul_self_nonneg _)) h).elim
  intro z hz
  induction hz with
  | refl =>
    right
    refine ⟨⟨0, 1, .nil, ?_⟩, mul_self_pos.mpr (hx i)⟩
    rw [one_smul]; exact fun j => mul_self_pos.mpr (hx j)
  | @tail y z _ h ih =>
    rcases ih with h'|⟨⟨n,w,hw,hc⟩,hp⟩
    · exact .inl h'
    rcases h with h|h
    · exact .inr ⟨⟨_, _, hw, sameChamber_trans f hc h⟩, same_sign hp
        (by rw [mul_comm]; exact h i)⟩
    by_cases hiy : f i y * f i z < 0
    · have h' := A.step_word hw hc (A.adjacent h hiy).2
      left
      exact ⟨_, by simpa using h'.mul (Word.inv A hw)⟩
    · obtain ⟨j, hj⟩ := h.2.2.choose_spec.1
      obtain ⟨hs, hj'⟩ := A.adjacent h (h.2.2.choose_spec.2.1 j hj)
      have hpos := lt_of_le_of_ne (le_of_not_gt hiy) (mul_ne_zero (h.1 i) (h.2.1 i)).symm
      right
      refine ⟨⟨_, _, A.step_word hw hc hj', ?_⟩, same_sign hp (by rwa [mul_comm])⟩
      rw [mul_smul]
      exact sameChamber_trans f (A.same_smul _ hc) hs

private theorem word_of_mem [Finite ι] (hx : Regular f x) (hw : w ∈ Subgroup.closure (Set.range r)) :
    ∃ n, Word f r x n w := by
  induction hw using Subgroup.closure_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact A.generator_word hx i
  | one => exact ⟨0, .nil⟩
  | mul _ _ _ _ hw hv =>
    obtain ⟨_, hw⟩ := hw
    obtain ⟨_, hv⟩ := hv
    exact ⟨_, hw.mul hv⟩
  | inv _ _ hw => obtain ⟨_, hw⟩ := hw; exact ⟨_, Word.inv A hw⟩

private theorem exchange (hw : Word f r x n w) (j : ι) (hj : f j x * f j (w • x) < 0) :
    ∃ m < n, Word f r x m (r j * w) := by
  induction hw generalizing j with
  | nil => rw [one_smul] at hj; exact (not_lt_of_ge (mul_self_nonneg _) hj).elim
  | @cons n w i hi hw ih =>
    by_cases hji : r j = r i
    · rw [hji, ← mul_assoc, A.inv, one_mul]
      exact ⟨_, Nat.lt_succ_self _, hw⟩
    obtain ⟨k, hk, he⟩ := A.pull (r i) j
    have hs := hi j hji
    rw [hk] at hs
    rw [mul_smul, hk] at hj
    have hneg : f k x * f k (w • x) < 0 := by
      rw [← neg_pos, ← neg_mul]
      apply same_sign (c := -f j x)
      · rw [neg_mul_neg, mul_comm]; exact hs
      · rw [mul_neg, mul_comm, neg_pos]; exact hj
    obtain ⟨m, hm, hv⟩ := ih k hneg
    rw [← mul_assoc, he, mul_assoc]
    exact ⟨m+1, Nat.succ_lt_succ hm, .cons i hi hv⟩

/-- The subgroup generated by the reflections has trivial chamber stabilizers. -/
theorem eq_one_of_sameChamber [Finite ι] (hx : Regular f x)
    (hw : w ∈ Subgroup.closure (Set.range r)) (hs : SameChamber f x (w • x)) : w = 1 := by
  classical
  have hex := A.word_of_mem hx hw
  suffices ∀ n w, Word f r x n w → SameChamber f x (w • x) →
      (∀ m, Word f r x m w → n ≤ m) → w = 1 from
    this _ _ (Nat.find_spec hex) hs (fun _ hm => Nat.find_min' hex hm)
  rintro n w h hc hmin
  cases h with
  | nil => rfl
  | @cons k v i hi hv =>
    have hp := hc i
    rw [mul_smul, A.neg, mul_neg, neg_pos] at hp
    obtain ⟨m, hm, hm'⟩ := A.exchange hv i hp
    exact (not_lt_of_ge (hmin m hm') (Nat.lt_succ_of_lt hm)).elim

/-- Distinct elements of the reflection subgroup act distinctly on a regular vector. -/
theorem orbit_injective [Finite ι] (hx : Regular f x) (hgen : Subgroup.closure (Set.range r) = ⊤) :
    Function.Injective fun w : W => w • x := by
  intro v w h
  change v • x = w • x at h
  apply inv_mul_eq_one.mp
  apply A.eq_one_of_sameChamber hx (by rw [hgen]; exact Subgroup.mem_top _)
  rw [mul_smul, ← h, inv_smul_smul]
  exact fun i => mul_self_pos.mpr (hx i)

end ReflectionArrangement
end Langlands.LinearAlgebra.FiniteHyperplaneSegment
