import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointModel

/-! # Root vectors of the dual Lie algebra and bases of its restricted weight spaces -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix Classical

universe v

namespace ClassicalAdjoint

section Weights

variable {k : Kind} {n : ℕ}

theorem ne_linear_of_not_lt {a : Fin (size k n)} (h₁ : ¬ a.val < n) : k ≠ .linear := by
  intro hk; subst hk; exact h₁ a.2

/-- The pairing of two coordinate weights. -/
theorem dot_weight (a b : Fin (size k n)) :
    weight k n a ⬝ᵥ weight k n b =
      (if b = a then 1 else 0) - (if k ≠ .linear ∧ b = a.rev then 1 else 0) := by
  by_cases h₁ : a.val < n
  · have e : (low ⟨a.val, h₁⟩ : Fin (size k n)) = a := Fin.ext rfl
    rw [weight_of_lt h₁, axis, single_dotProduct, one_mul, weight_apply, e]
  · have hk := ne_linear_of_not_lt h₁
    by_cases h₂ : a.rev.val < n
    · have e : (low ⟨a.rev.val, h₂⟩ : Fin (size k n)) = a.rev := Fin.ext rfl
      rw [weight_of_rev_lt h₁ h₂, axis, neg_dotProduct, single_dotProduct, one_mul, weight_apply,
        e, Fin.rev_rev]
      simp only [hk, ne_eq, not_false_eq_true, true_and]
      ring
    · have hs := size_cases (n := n) hk
      have hr := Fin.val_rev a
      have ha := a.2
      have hra : a.rev = a := by ext; omega
      rw [weight_of_not_lt h₁ h₂, zero_dotProduct, hra]
      simp [hk]

/-- Distinct coordinates have distinct weights. -/
theorem weight_injective {a b : Fin (size k n)} (h : weight k n a = weight k n b) : a = b := by
  have h1 := dot_weight (k := k) (n := n) a a
  have h2 := dot_weight (k := k) (n := n) a b
  have h3 := dot_weight (k := k) (n := n) b b
  rw [← h] at h2 h3
  rw [h1] at h2 h3
  by_contra hab
  have hba : ¬ b = a := fun e => hab e.symm
  by_cases hP : k ≠ .linear ∧ a = a.rev
  · by_cases hR : k ≠ .linear ∧ b = b.rev
    · apply hab
      have e1 := congrArg Fin.val hP.2
      have e2 := congrArg Fin.val hR.2
      simp only [Fin.val_rev] at e1 e2
      ext; omega
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hP), ite_eq_right_of_eq_false _ _ (eq_false hR)] at h3
      simp at h3
  · simp only [hP, hba, ↓reduceIte] at h2
    split_ifs at h2 <;> norm_num at h2

theorem weight_sub_eq_aux {i j i' j' : Fin (size k n)} (hij : i ≠ j)
    (hi : ¬ (k ≠ .linear ∧ i = i.rev))
    (h : weight k n i - weight k n j = weight k n i' - weight k n j') :
    (i' = i ∧ j' = j) ∨ (k ≠ .linear ∧ i' = j.rev ∧ j' = i.rev) := by
  have hA : weight k n i + weight k n j' = weight k n i' + weight k n j :=
    sub_eq_sub_iff_add_eq_add.mp h
  by_cases hii : i' = i
  · left
    refine ⟨hii, weight_injective ?_⟩
    subst hii
    exact (add_left_cancel hA)
  · have e := congrArg (dotProduct (weight k n i)) hA
    simp only [dotProduct_add, dot_weight] at e
    have hji : ¬ j = i := fun e => hij e.symm
    have hQ : k ≠ .linear ∧ j' = i.rev := by
      by_contra hQ
      simp only [hi, hQ, hji, hii, ↓reduceIte] at e
      split_ifs at e <;> norm_num at e
    right
    refine ⟨hQ.1, ?_, hQ.2⟩
    apply weight_injective
    rw [hQ.2, weight_rev hQ.1] at hA
    rw [weight_rev hQ.1]
    have : weight k n i' + weight k n j = 0 := by rw [← hA]; abel
    exact eq_neg_of_add_eq_zero_left this

/-- Two coordinate pairs with the same weight difference agree, or are exchanged
by the reversal of the form. -/
theorem weight_sub_eq {i j i' j' : Fin (size k n)} (hij : i ≠ j)
    (h : weight k n i - weight k n j = weight k n i' - weight k n j') :
    (i' = i ∧ j' = j) ∨ (k ≠ .linear ∧ i' = j.rev ∧ j' = i.rev) := by
  by_cases hi : k ≠ .linear ∧ i = i.rev
  · have hk := hi.1
    have hj : ¬ (k ≠ .linear ∧ j.rev = j.rev.rev) := by
      rintro ⟨-, hj⟩
      rw [Fin.rev_rev] at hj
      apply hij
      have e1 := congrArg Fin.val hi.2
      have e2 := congrArg Fin.val hj
      simp only [Fin.val_rev] at e1 e2
      ext; omega
    have h' : weight k n j.rev - weight k n i.rev = weight k n j'.rev - weight k n i'.rev := by
      rw [weight_rev hk, weight_rev hk, weight_rev hk, weight_rev hk,
        show -weight k n j' - -weight k n i' = weight k n i' - weight k n j' by abel, ← h]
      abel
    have hji : j.rev ≠ i.rev := fun e => hij (Fin.rev_injective e).symm
    rcases weight_sub_eq_aux hji hj h' with ⟨e1, e2⟩ | ⟨-, e1, e2⟩
    · left
      exact ⟨Fin.rev_injective e2, Fin.rev_injective e1⟩
    · right
      rw [Fin.rev_rev] at e1 e2
      refine ⟨hk, ?_, ?_⟩
      · rw [← e2, Fin.rev_rev]
      · rw [← e1, Fin.rev_rev]
  · exact weight_sub_eq_aux hij hi h

end Weights

section LieEntries

variable {k : Kind} {n : ℕ}

/-- The sign `ε` with `Gᵀ = ε G` and `G * G = ε` for the Gram matrix `G`:
`-1` for `Sp 2n` and `1` otherwise. -/
def formSign (k : Kind) : ℂ := if k = .odd then -1 else 1

theorem formSign_mul_self (k : Kind) : formSign k * formSign k = 1 := by
  unfold formSign; split_ifs <;> norm_num

theorem gramSign_mul_self (a : Fin (size k n)) : gramSign k n a * gramSign k n a = 1 := by
  unfold gramSign; split_ifs <;> norm_num

theorem gramSign_rev (a : Fin (size k n)) :
    gramSign k n a.rev = formSign k * gramSign k n a := by
  have h := gramSign_mul_rev a
  have hsq := gramSign_mul_self a
  unfold formSign
  linear_combination gramSign k n a * h - gramSign k n a.rev * hsq

theorem gramSign_of_ne_odd (ho : k ≠ .odd) (a : Fin (size k n)) : gramSign k n a = 1 := by
  simp [gramSign, ho]

theorem gram_transpose : (gram k n)ᵀ = formSign k • gram k n := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.smul_apply, gram_apply, gram_apply, smul_eq_mul]
  by_cases h : b = a.rev
  · subst h
    simp [gramSign_rev]
  · have h' : ¬ a = b.rev := fun e => h (by rw [e, Fin.rev_rev])
    simp only [h, h', ↓reduceIte, mul_zero]

theorem transpose_mul_gram_apply (X : Mat (size k n)) (a b : Fin (size k n)) :
    (Xᵀ * gram k n) b a = X a.rev b * gramSign k n a.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.rev]
  · simp only [Matrix.transpose_apply, gram_apply, Fin.rev_rev, ↓reduceIte]
  · intro c _ hc
    have : ¬ a = c.rev := fun e => hc (by rw [e, Fin.rev_rev])
    simp only [gram_apply, this, ↓reduceIte, mul_zero]
  · simp

theorem gram_mul_apply (X : Mat (size k n)) (a b : Fin (size k n)) :
    (gram k n * X) b a = gramSign k n b * X b.rev a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.rev]
  · simp only [gram_apply, ↓reduceIte]
  · intro c _ hc
    simp only [gram_apply, hc, ↓reduceIte, zero_mul]
  · simp

/-- The entry `(b, a)` of `Xᵀ G + G X` for an element of the dual Lie algebra. -/
theorem lie_entry {X : Mat (size k n)} (hX : X ∈ lie k n) (hk : k ≠ .linear)
    (a b : Fin (size k n)) :
    gramSign k n a.rev * X a.rev b + gramSign k n b * X b.rev a = 0 := by
  have h := congrFun (congrFun (hX hk) b) a
  rw [Matrix.add_apply, transpose_mul_gram_apply, gram_mul_apply, Matrix.zero_apply] at h
  linear_combination h

/-- Entrywise criterion for membership in the dual Lie algebra. -/
theorem mem_lie_of_entry {X : Mat (size k n)}
    (h : k ≠ .linear → ∀ a b : Fin (size k n),
      gramSign k n a.rev * X a.rev b + gramSign k n b * X b.rev a = 0) : X ∈ lie k n := by
  intro hk
  ext b a
  rw [Matrix.add_apply, transpose_mul_gram_apply, gram_mul_apply, Matrix.zero_apply]
  linear_combination h hk a b

theorem lie_rev {X : Mat (size k n)} (hX : X ∈ lie k n) (hk : k ≠ .linear)
    (i j : Fin (size k n)) :
    gramSign k n j * X j.rev i.rev = -(gramSign k n i * X i j) := by
  have h := lie_entry hX hk i.rev j
  rw [Fin.rev_rev] at h
  linear_combination h

/-- The entries of an element of the dual Lie algebra at the pairs `(i, j)` and
`(j.rev, i.rev)` vanish together. -/
theorem lie_rev_eq_zero {X : Mat (size k n)} (hX : X ∈ lie k n) (hk : k ≠ .linear)
    {i j : Fin (size k n)} (h : X i j = 0) : X j.rev i.rev = 0 := by
  have e := lie_rev hX hk i j
  rw [h, mul_zero, neg_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (gramSign_ne_zero j)

theorem lie_eq_zero_of_rev {X : Mat (size k n)} (hX : X ∈ lie k n) (hk : k ≠ .linear)
    {i j : Fin (size k n)} (h : X j.rev i.rev = 0) : X i j = 0 := by
  have e := lie_rev_eq_zero hX hk h
  rwa [Fin.rev_rev, Fin.rev_rev] at e

/-- For the orthogonal dual groups the antidiagonal entries of the Lie algebra vanish. -/
theorem lie_antidiag {X : Mat (size k n)} (hX : X ∈ lie k n) (hk : k ≠ .linear)
    (ho : k ≠ .odd) (c : Fin (size k n)) : X c c.rev = 0 := by
  have e := lie_rev hX hk c c.rev
  rw [Fin.rev_rev, gramSign_of_ne_odd ho, gramSign_of_ne_odd ho] at e
  linear_combination e / 2

end LieEntries

section RootVectors

variable {k : Kind} {n : ℕ}

/-- The root vector of a pair `p` of coordinates: the elementary matrix at `p`,
corrected outside the linear case by the entry at `(p.2.rev, p.1.rev)` making it
an element of the dual Lie algebra. -/
def rootVec (p : Fin (size k n) × Fin (size k n)) : Mat (size k n) :=
  Matrix.single p.1 p.2 1 -
    (if k = .linear then 0 else Matrix.single p.2.rev p.1.rev (gramSign k n p.1 * gramSign k n p.2))

theorem rootVec_apply (p : Fin (size k n) × Fin (size k n)) (c d : Fin (size k n)) :
    rootVec p c d = (if p.1 = c ∧ p.2 = d then 1 else 0) -
      (if k ≠ .linear ∧ p.2.rev = c ∧ p.1.rev = d then gramSign k n p.1 * gramSign k n p.2
        else 0) := by
  unfold rootVec
  by_cases hk : k = .linear
  · simp [hk, Matrix.single_apply]
  · simp [hk, Matrix.single_apply]

theorem rootVec_mem (p : Fin (size k n) × Fin (size k n)) : rootVec p ∈ lie k n := by
  apply mem_lie_of_entry
  intro hk a b
  have hC : (p.1 = b.rev ∧ p.2 = a) ↔ (p.2.rev = a.rev ∧ p.1.rev = b) := by
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨by rw [e2], by rw [e1, Fin.rev_rev]⟩
    · rintro ⟨e1, e2⟩; exact ⟨by rw [← e2, Fin.rev_rev], Fin.rev_injective e1⟩
  have hD : (p.2.rev = b.rev ∧ p.1.rev = a) ↔ (p.1 = a.rev ∧ p.2 = b) := by
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨by rw [← e2, Fin.rev_rev], Fin.rev_injective e1⟩
    · rintro ⟨e1, e2⟩; exact ⟨by rw [e2], by rw [e1, Fin.rev_rev]⟩
  simp only [rootVec_apply, hk, ne_eq, not_false_eq_true, true_and, hC, hD]
  have h0 := gramSign_mul_self p.1
  have h1 := gramSign_mul_self p.2
  by_cases hA : p.1 = a.rev ∧ p.2 = b <;> by_cases hB : p.2.rev = a.rev ∧ p.1.rev = b
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB)]
    obtain ⟨e1, e2⟩ := hA
    rw [← e1, ← e2]
    linear_combination (-gramSign k n p.1) * h1 + (-gramSign k n p.2) * h0
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hB)]
    obtain ⟨e1, e2⟩ := hA
    rw [← e1, ← e2]
    linear_combination (-gramSign k n p.1) * h1
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_left_of_eq_true _ _ (eq_true hB)]
    obtain ⟨e1, e2⟩ := hB
    rw [← e1, ← e2, gramSign_rev p.2, gramSign_rev p.1]
    linear_combination (-formSign k * gramSign k n p.1) * h1
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hB)]
    ring

/-- A root vector is supported on its pair and on the reversed pair. -/
theorem rootVec_support {p : Fin (size k n) × Fin (size k n)} {c d : Fin (size k n)}
    (h : rootVec p c d ≠ 0) :
    (p.1 = c ∧ p.2 = d) ∨ (k ≠ .linear ∧ p.2.rev = c ∧ p.1.rev = d) := by
  rw [rootVec_apply] at h
  by_cases h1 : p.1 = c ∧ p.2 = d
  · exact Or.inl h1
  · by_cases h2 : k ≠ .linear ∧ p.2.rev = c ∧ p.1.rev = d
    · exact Or.inr h2
    · exfalso
      apply h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
        sub_zero]

/-- The entries of a root vector have the weight of its pair. -/
theorem weight_sub_of_rootVec {p : Fin (size k n) × Fin (size k n)} {c d : Fin (size k n)}
    (h : rootVec p c d ≠ 0) : weight k n c - weight k n d = weight k n p.1 - weight k n p.2 := by
  rcases rootVec_support h with ⟨rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · rfl
  · rw [weight_rev hk, weight_rev hk]
    abel

theorem rootVec_self_ne_zero {p : Fin (size k n) × Fin (size k n)}
    (h : k = .linear ∨ k = .odd ∨ p.2 ≠ p.1.rev) : rootVec p p.1 p.2 ≠ 0 := by
  rw [rootVec_apply]
  by_cases hc : k ≠ .linear ∧ p.2.rev = p.1 ∧ p.1.rev = p.2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have ho : k = .odd := by
      rcases h with h | h | h
      · exact absurd h hc.1
      · exact h
      · exact absurd hc.2.2.symm h
    have e : gramSign k n p.1 * gramSign k n p.1.rev = -1 := by
      rw [gramSign_mul_rev]; simp [ho]
    rw [← hc.2.2, e]
    norm_num
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    norm_num

end RootVectors

section Positive

variable {k : Kind} {n : ℕ}

theorem diff_mem_positive {i j : Fin n} (h : i < j) : axis i - axis j ∈ positive k n := by
  have hd : axis i - axis j ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2).image (fun p => axis p.1 - axis p.2) :=
    Finset.mem_image.mpr ⟨(i, j), by simp [h], rfl⟩
  cases k <;> simp only [positive, Finset.mem_union] <;> tauto

theorem sum_mem_positive (hk : k ≠ .linear) {i j : Fin n} (h : i < j) :
    axis i + axis j ∈ positive k n := by
  have hd : axis i + axis j ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 < p.2).image (fun p => axis p.1 + axis p.2) :=
    Finset.mem_image.mpr ⟨(i, j), by simp [h], rfl⟩
  cases k <;> simp only [positive, Finset.mem_union] <;> first | exact absurd rfl hk | tauto

theorem double_mem_positive (i : Fin n) : axis i + axis i ∈ positive .odd n := by
  simp only [positive, Finset.mem_union]
  right; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem axis_mem_positive (i : Fin n) : axis i ∈ positive .symplectic n := by
  simp only [positive, Finset.mem_union]
  right; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Only the dual group `SO (2n+1)` has a middle coordinate. -/
theorem symplectic_of_mid {a : Fin (size k n)} (h₁ : ¬ a.val < n) (h₂ : ¬ a.rev.val < n) :
    k = .symplectic := by
  have hr := Fin.val_rev a
  have ha := a.2
  cases k
  · exact absurd ha h₁
  · have hs : size .odd n = 2 * n := rfl
    omega
  · rfl
  · have hs : size .even n = 2 * n := rfl
    omega

/-- The weight difference of two coordinates in increasing order is a positive root,
except for the opposite coordinates of the orthogonal dual groups. -/
theorem weight_sub_mem_positive {i j : Fin (size k n)} (hij : i < j)
    (hr : k = .linear ∨ k = .odd ∨ j ≠ i.rev) :
    weight k n i - weight k n j ∈ positive k n := by
  have hri := Fin.val_rev i
  have hrj := Fin.val_rev j
  have hlt : i.val < j.val := hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · rw [weight_of_lt hi, weight_of_lt hj]
      exact diff_mem_positive (Fin.mk_lt_mk.mpr hlt)
    · have hk := ne_linear_of_not_lt hj
      have hs := size_cases (n := n) hk
      by_cases hj' : j.rev.val < n
      · rw [weight_of_lt hi, weight_of_rev_lt hj hj', sub_neg_eq_add]
        rcases lt_trichotomy i.val j.rev.val with h | h | h
        · exact sum_mem_positive hk (Fin.mk_lt_mk.mpr h)
        · have hji : j = i.rev := by ext; rw [Fin.val_rev]; omega
          have ho : k = .odd := by
            rcases hr with h' | h' | h'
            · exact absurd h' hk
            · exact h'
            · exact absurd hji h'
          subst ho
          have e : (⟨j.rev.val, hj'⟩ : Fin n) = ⟨i.val, hi⟩ := Fin.ext h.symm
          rw [e]
          exact double_mem_positive _
        · rw [add_comm]; exact sum_mem_positive hk (Fin.mk_lt_mk.mpr h)
      · have hsp := symplectic_of_mid hj hj'
        subst hsp
        rw [weight_of_lt hi, weight_of_not_lt hj hj', sub_zero]
        exact axis_mem_positive _
  · have hk := ne_linear_of_not_lt hi
    have hs := size_cases (n := n) hk
    have hj : ¬ j.val < n := by omega
    have hj' : j.rev.val < n := by omega
    by_cases hi' : i.rev.val < n
    · rw [weight_of_rev_lt hi hi', weight_of_rev_lt hj hj', neg_sub_neg]
      exact diff_mem_positive (Fin.mk_lt_mk.mpr (by omega))
    · have hsp := symplectic_of_mid hi hi'
      subst hsp
      rw [weight_of_not_lt hi hi', weight_of_rev_lt hj hj', zero_sub, neg_neg]
      exact axis_mem_positive _

theorem level_mem_splitCenter {L : Levi k n} (hL : L.Standard) : L.level ∈ L.splitCenter :=
  ⟨hL.2.2, fun _ hr => (Finset.mem_filter.mp hr).2⟩

theorem restrict_eq_zero_of_dot {L : Levi k n} {α : Lattice n} (hα : α ∈ positive k n)
    (h : dotProduct α L.level = 0) : restrict L α = 0 := by
  ext y
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  split_ifs with hy
  · exact hy.2 α (Finset.mem_filter.mpr ⟨hα, h⟩)
  · rfl

/-- A positive root never restricts to the negative of a positive weight of a standard Levi. -/
theorem restrict_ne_neg {L : Levi k n} (hL : L.Standard) {β : Weight n}
    (hβ : β ∈ positiveWeights L) {d : Lattice n} (hd : d ∈ positive k n) :
    restrict L d ≠ -β := by
  intro h
  simp only [positiveWeights, CorootFibres.positive, Finset.mem_erase, Finset.mem_image] at hβ
  obtain ⟨hβ0, α, hα, rfl⟩ := hβ
  have e := congrFun h L.level
  have hlev := level_mem_splitCenter hL
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.neg_apply, hlev, ↓reduceIte] at e
  have h1 := hL.1 d hd
  have h2 := hL.1 α hα
  exact hβ0 (restrict_eq_zero_of_dot hα (by omega))

end Positive

section Lead

variable {k : Kind} {n : ℕ}

/-- A coordinate pair representing the positive root `α`: distinct coordinates of
weight difference `α`, the first of the two pairs exchanged by the form, at which
the root vector does not vanish. -/
def LeadPair (α : Lattice n) (p : Fin (size k n) × Fin (size k n)) : Prop :=
  p.1 ≠ p.2 ∧ weight k n p.1 - weight k n p.2 = α ∧
    (k = .linear ∨ p.1.val + p.2.val + 1 ≤ size k n) ∧ (k = .linear ∨ k = .odd ∨ p.2 ≠ p.1.rev)

theorem weight_low (i : Fin n) : weight k n (low i) = axis i := by
  rw [weight_of_lt (a := low i) i.2]; rfl

theorem leadPair_diff {i j : Fin n} (h : i < j) :
    LeadPair (k := k) (axis i - axis j) (low i, low j) := by
  have hij : i.val < j.val := h
  have hj := j.2
  have hl : (low (k := k) j).val = j.val := rfl
  have hl' : (low (k := k) i).val = i.val := rfl
  have hr := Fin.val_rev (low (k := k) i)
  unfold LeadPair
  dsimp only
  refine ⟨fun e => absurd (congrArg Fin.val e) (by omega), by rw [weight_low, weight_low], ?_, ?_⟩
  · by_cases hk : k = .linear
    · exact Or.inl hk
    · have hs := size_cases (n := n) hk
      right; omega
  · by_cases hk : k = .linear
    · exact Or.inl hk
    · have hs := size_cases (n := n) hk
      right; right
      intro e
      have := congrArg Fin.val e
      omega

theorem leadPair_sum (hk : k ≠ .linear) {i j : Fin n} (h : i < j) :
    LeadPair (k := k) (axis i + axis j) (low i, (low j).rev) := by
  have hij : i.val < j.val := h
  have hj := j.2
  have hs := size_cases (n := n) hk
  have hr := Fin.val_rev (low (k := k) j)
  have hr' := Fin.val_rev (low (k := k) i)
  have hl : (low (k := k) j).val = j.val := rfl
  have hl' : (low (k := k) i).val = i.val := rfl
  unfold LeadPair
  dsimp only
  refine ⟨fun e => absurd (congrArg Fin.val e) (by omega),
    by rw [weight_low, weight_rev hk, weight_low, sub_neg_eq_add], Or.inr (by omega), ?_⟩
  right; right
  intro e
  have := congrArg Fin.val e
  omega

theorem leadPair_double (i : Fin n) :
    LeadPair (k := .odd) (axis i + axis i) (low i, (low i).rev) := by
  have hi := i.2
  have hs : size .odd n = 2 * n := rfl
  have hr := Fin.val_rev (low (k := .odd) i)
  have hl : (low (k := .odd) i).val = i.val := rfl
  unfold LeadPair
  dsimp only
  refine ⟨fun e => absurd (congrArg Fin.val e) (by omega),
    by rw [weight_low, weight_rev (by decide), weight_low, sub_neg_eq_add], Or.inr (by omega),
    Or.inr (Or.inl rfl)⟩

/-- The middle coordinate of `SO (2n+1)`. -/
def mid (n : ℕ) : Fin (size .symplectic n) := ⟨n, by show n < 2 * n + 1; omega⟩

theorem weight_mid : weight .symplectic n (mid n) = 0 := by
  have hr := Fin.val_rev (mid n)
  have hs : size .symplectic n = 2 * n + 1 := rfl
  have hm : (mid n).val = n := rfl
  exact weight_of_not_lt (by omega) (by omega)

theorem leadPair_axis (i : Fin n) :
    LeadPair (k := .symplectic) (axis i) (low i, mid n) := by
  have hi := i.2
  have hs : size .symplectic n = 2 * n + 1 := rfl
  have hr := Fin.val_rev (low (k := .symplectic) i)
  have hl : (low (k := .symplectic) i).val = i.val := rfl
  have hm : (mid n).val = n := rfl
  unfold LeadPair
  dsimp only
  refine ⟨fun e => absurd (congrArg Fin.val e) (by omega),
    by rw [weight_low, weight_mid, sub_zero], Or.inr (by omega), Or.inr (Or.inr ?_)⟩
  intro e
  have := congrArg Fin.val e
  omega

theorem exists_lead {α : Lattice n} (hα : α ∈ positive k n) : ∃ p, LeadPair (k := k) α p := by
  cases k <;> simp only [positive, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hα
  · obtain ⟨⟨i, j⟩, h, rfl⟩ := hα
    exact ⟨_, leadPair_diff h⟩
  · rcases hα with (⟨⟨i, j⟩, h, rfl⟩ | ⟨⟨i, j⟩, h, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, leadPair_diff h⟩
    · exact ⟨_, leadPair_sum (by decide) h⟩
    · exact ⟨_, leadPair_double i⟩
  · rcases hα with (⟨⟨i, j⟩, h, rfl⟩ | ⟨⟨i, j⟩, h, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, leadPair_diff h⟩
    · exact ⟨_, leadPair_sum (by decide) h⟩
    · exact ⟨_, leadPair_axis i⟩
  · rcases hα with ⟨⟨i, j⟩, h, rfl⟩ | ⟨⟨i, j⟩, h, rfl⟩
    · exact ⟨_, leadPair_diff h⟩
    · exact ⟨_, leadPair_sum (by decide) h⟩

theorem leadPair_unique {α : Lattice n} {p q : Fin (size k n) × Fin (size k n)}
    (hp : LeadPair α p) (hq : LeadPair α q) : p = q := by
  obtain ⟨hp0, hp1, hp2, -⟩ := hp
  obtain ⟨-, hq1, hq2, -⟩ := hq
  rcases weight_sub_eq hp0 (hp1.trans hq1.symm) with ⟨e1, e2⟩ | ⟨hk, e1, e2⟩
  · exact Prod.ext e1.symm e2.symm
  · have hpv := hp2.resolve_left hk
    have hqv := hq2.resolve_left hk
    have f1 := congrArg Fin.val e1
    have f2 := congrArg Fin.val e2
    rw [Fin.val_rev] at f1 f2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The canonical coordinate pair of a positive root. -/
def lead {α : Lattice n} (hα : α ∈ positive k n) : Fin (size k n) × Fin (size k n) :=
  Classical.choose (exists_lead hα)

theorem lead_spec {α : Lattice n} (hα : α ∈ positive k n) : LeadPair α (lead hα) :=
  Classical.choose_spec (exists_lead hα)

theorem lead_eq {α : Lattice n} (hα : α ∈ positive k n) {p : Fin (size k n) × Fin (size k n)}
    (hp : LeadPair α p) : lead hα = p :=
  leadPair_unique (lead_spec hα) hp

end Lead

section Supported

variable {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ} {ξ : Fin m → T} {β : T}

theorem supported_blocks_mul {M X : Mat m} (hM : Blocks ξ false M) (hX : Supported ξ β X) :
    Supported ξ β (M * X) := by
  intro c d h
  by_contra hne
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h1 : M c e = 0
  · rw [h1, zero_mul]
  · by_cases h2 : X e d = 0
    · rw [h2, mul_zero]
    · exfalso
      apply hne
      have e1 := hM c e h1
      simp only [Bool.false_eq_true, ↓reduceIte] at e1
      rw [e1]
      exact hX e d h2

theorem supported_mul_blocks {M X : Mat m} (hM : Blocks ξ false M) (hX : Supported ξ β X) :
    Supported ξ β (X * M) := by
  intro c d h
  by_contra hne
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h1 : M e d = 0
  · rw [h1, mul_zero]
  · by_cases h2 : X c e = 0
    · rw [h2, zero_mul]
    · exfalso
      apply hne
      have e1 := hM e d h1
      simp only [Bool.false_eq_true, ↓reduceIte] at e1
      rw [← e1]
      exact hX c e h2

end Supported

section Basis

variable {k : Kind} {n : ℕ} {L : Levi k n} {β : Weight n}

/-- The elements of the dual Lie algebra supported on coordinate pairs of
restricted weight `β`. -/
def rootSpace (L : Levi k n) (β : Weight n) : Submodule ℂ (Mat (size k n)) where
  carrier := {X | X ∈ lie k n ∧ Supported (fun a => restrict L (weight k n a)) β X}
  zero_mem' := ⟨(lie k n).zero_mem, fun i j h => (h (Matrix.zero_apply i j)).elim⟩
  add_mem' := by
    rintro X Y ⟨hX, sX⟩ ⟨hY, sY⟩
    refine ⟨(lie k n).add_mem hX hY, fun i j h => ?_⟩
    by_cases e : X i j = 0
    · exact sY i j (fun e' => h (by simp [e, e']))
    · exact sX i j e
  smul_mem' := by
    rintro c X ⟨hX, sX⟩
    exact ⟨(lie k n).smul_mem c hX, fun i j h => sX i j (fun e => h (by simp [e]))⟩

theorem mem_rootSpace {X : Mat (size k n)} :
    X ∈ rootSpace L β ↔ X ∈ lie k n ∧ Supported (fun a => restrict L (weight k n a)) β X :=
  Iff.rfl

theorem lines_pos (a : lines L β) : a.val ∈ positive k n := (Finset.mem_filter.mp a.2).1

theorem lines_restrict (a : lines L β) : restrict L a.val = β := (Finset.mem_filter.mp a.2).2

/-- The canonical coordinate pair of a positive root restricting to `β`. -/
def leadOf (a : lines L β) : Fin (size k n) × Fin (size k n) := lead (lines_pos a)

theorem leadOf_spec (a : lines L β) : LeadPair a.val (leadOf a) := lead_spec _

theorem rootVec_mem_rootSpace (a : lines L β) : rootVec (leadOf a) ∈ rootSpace L β := by
  refine mem_rootSpace.mpr ⟨rootVec_mem _, fun c d h => ?_⟩
  rw [← map_sub, weight_sub_of_rootVec h, (leadOf_spec a).2.1, lines_restrict]

theorem rootVec_lead_self (a : lines L β) : rootVec (leadOf a) (leadOf a).1 (leadOf a).2 ≠ 0 :=
  rootVec_self_ne_zero (leadOf_spec a).2.2.2

theorem rootVec_lead_ne {a b : lines L β} (hab : a ≠ b) :
    rootVec (leadOf b) (leadOf a).1 (leadOf a).2 = 0 := by
  by_contra h
  have e := weight_sub_of_rootVec h
  rw [(leadOf_spec a).2.1, (leadOf_spec b).2.1] at e
  exact hab (Subtype.ext e)

/-- An element of a root space of a positive weight of a standard Levi vanishing at
all the canonical pairs is zero. -/
theorem eq_zero_of_lead (hL : L.Standard) (hβ : β ∈ positiveWeights L) {Z : Mat (size k n)}
    (hZ : Z ∈ rootSpace L β) (h0 : ∀ a : lines L β, Z (leadOf a).1 (leadOf a).2 = 0) :
    Z = 0 := by
  obtain ⟨hlie, hsup⟩ := mem_rootSpace.mp hZ
  have hβ0 : β ≠ 0 := (Finset.mem_erase.mp hβ).1
  ext c d
  rw [Matrix.zero_apply]
  by_contra hcd
  have hw := hsup c d hcd
  have hne : c ≠ d := by
    rintro rfl
    rw [sub_self] at hw
    exact hβ0 hw.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hx : k ≠ .linear ∧ k ≠ .odd ∧ d = c.rev
    · exact hcd (by rw [hx.2.2]; exact lie_antidiag hlie hx.1 hx.2.1 c)
    · have hr : k = .linear ∨ k = .odd ∨ d ≠ c.rev := by tauto
      have hpos := weight_sub_mem_positive hlt hr
      have hres : restrict L (weight k n c - weight k n d) = β := by rw [map_sub]; exact hw
      have ha : weight k n c - weight k n d ∈ lines L β := Finset.mem_filter.mpr ⟨hpos, hres⟩
      have hl := (leadOf_spec ⟨_, ha⟩).2.1
      have hz := h0 ⟨_, ha⟩
      rcases weight_sub_eq hne hl.symm with ⟨e1, e2⟩ | ⟨hk, e1, e2⟩
      · rw [e1, e2] at hz
        exact hcd hz
      · rw [e1, e2] at hz
        exact hcd (lie_eq_zero_of_rev hlie hk hz)
  · by_cases hx : k ≠ .linear ∧ k ≠ .odd ∧ c = d.rev
    · apply hcd
      rw [hx.2.2]
      have e := lie_antidiag hlie hx.1 hx.2.1 d.rev
      rwa [Fin.rev_rev] at e
    · have hr : k = .linear ∨ k = .odd ∨ c ≠ d.rev := by tauto
      have hpos := weight_sub_mem_positive hlt hr
      have hres : restrict L (weight k n d - weight k n c) = -β := by
        rw [map_sub, ← hw]; abel
      exact restrict_ne_neg hL hβ hpos hres

/-- The root vectors of the positive roots restricting to `β`. -/
def rootFamily (L : Levi k n) (β : Weight n) (a : lines L β) : rootSpace L β :=
  ⟨rootVec (leadOf a), rootVec_mem_rootSpace a⟩

theorem rootFamily_linearIndependent : LinearIndependent ℂ (rootFamily L β) := by
  apply LinearIndependent.of_comp (rootSpace L β).subtype
  rw [linearIndependent_iff']
  intro s g hg a ha
  have e := congrFun (congrFun hg (leadOf a).1) (leadOf a).2
  simp only [Function.comp_apply, Submodule.subtype_apply, rootFamily, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
  rw [Finset.sum_eq_single a] at e
  · exact (mul_eq_zero.mp e).resolve_right (rootVec_lead_self a)
  · intro b _ hb
    rw [rootVec_lead_ne (Ne.symm hb), mul_zero]
  · intro h
    exact absurd ha h

theorem rootFamily_span (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    ⊤ ≤ Submodule.span ℂ (Set.range (rootFamily L β)) := by
  rintro ⟨X, hX⟩ -
  let c : lines L β → ℂ := fun a =>
    X (leadOf a).1 (leadOf a).2 / rootVec (leadOf a) (leadOf a).1 (leadOf a).2
  have hZ : X - ∑ a, c a • rootVec (leadOf a) ∈ rootSpace L β :=
    Submodule.sub_mem _ hX
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (rootVec_mem_rootSpace a))
  have h0 := eq_zero_of_lead hL hβ hZ (fun b => by
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp only [c]
      rw [div_mul_cancel₀ _ (rootVec_lead_self b), sub_self]
    · intro a _ hab
      rw [rootVec_lead_ne (Ne.symm hab), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h)
  have key : (⟨X, hX⟩ : rootSpace L β) = ∑ a, c a • rootFamily L β a := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, rootFamily]
    exact sub_eq_zero.mp h0
  rw [key]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The basis of root vectors of a root space of a positive weight of a standard Levi. -/
def rootBasis (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    Module.Basis (lines L β) ℂ (rootSpace L β) :=
  Module.Basis.mk rootFamily_linearIndependent (rootFamily_span hL hβ)

theorem rootBasis_apply (hL : L.Standard) (hβ : β ∈ positiveWeights L) (a : lines L β) :
    (rootBasis hL hβ a : Mat (size k n)) = rootVec (leadOf a) := by
  simp [rootBasis, rootFamily]

/-- Conjugation by an element of the dual group inside the dual Levi, on a root space. -/
def conjRoot {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val) (β : Weight n) :
    rootSpace L β ≃ₗ[ℂ] rootSpace L β where
  toFun X := ⟨h.val * X.val * (h⁻¹).val, mem_rootSpace.mpr ⟨conj_mem hh (mem_rootSpace.mp X.2).1,
    supported_mul_blocks (blocks_inv _ hb) (supported_blocks_mul hb (mem_rootSpace.mp X.2).2)⟩⟩
  invFun X := ⟨(h⁻¹).val * X.val * h.val, mem_rootSpace.mpr ⟨by
    simpa using conj_mem (inv_mem hh) (mem_rootSpace.mp X.2).1,
    supported_mul_blocks hb (supported_blocks_mul (blocks_inv _ hb) (mem_rootSpace.mp X.2).2)⟩⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [Matrix.mul_assoc])

theorem conjRoot_apply {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val) (X : rootSpace L β) :
    (conjRoot hh hb β X : Mat (size k n)) = h.val * X.val * (h⁻¹).val := rfl

variable {G : Type} [Group G] {ν : G →* ℂˣ} {A : WeilDeligneRepresentation.{0,0,v} ℂ G ν}

/-- A fibre of the restricted weights of a realization of the dual Lie algebra is
identified with the root space. -/
def fibreEquiv (ι : A ≃ₗ[ℂ] lie k n) (L : Levi k n) (β : Weight n) :
    space ((lie k n).subtype ∘ₗ ι.toLinearMap) (fun a => restrict L (weight k n a)) β
      ≃ₗ[ℂ] rootSpace L β where
  toFun x := ⟨(ι x.val).val, mem_rootSpace.mpr ⟨(ι x.val).2, x.2⟩⟩
  invFun X := ⟨ι.symm ⟨X.val, (mem_rootSpace.mp X.2).1⟩, by
    show Supported _ _ ((ι (ι.symm ⟨X.val, _⟩)).val)
    rw [LinearEquiv.apply_symm_apply]
    exact (mem_rootSpace.mp X.2).2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  left_inv x := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)

theorem fibreEquiv_apply (ι : A ≃ₗ[ℂ] lie k n) (x : space ((lie k n).subtype ∘ₗ ι.toLinearMap)
    (fun a => restrict L (weight k n a)) β) :
    (fibreEquiv ι L β x : Mat (size k n)) = ((lie k n).subtype ∘ₗ ι.toLinearMap) x.val := rfl

/-- The basis of a fibre whose matrices are the conjugates of the root vectors. -/
def fibreBasis (ι : A ≃ₗ[ℂ] lie k n) (hL : L.Standard) (hβ : β ∈ positiveWeights L)
    {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val) :
    Module.Basis (lines L β) ℂ
      (space ((lie k n).subtype ∘ₗ ι.toLinearMap) (fun a => restrict L (weight k n a)) β) :=
  ((rootBasis hL hβ).map (conjRoot hh hb β)).map (fibreEquiv ι L β).symm

theorem fibreBasis_apply (ι : A ≃ₗ[ℂ] lie k n) (hL : L.Standard) (hβ : β ∈ positiveWeights L)
    {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val) (a : lines L β) :
    ((lie k n).subtype ∘ₗ ι.toLinearMap) (fibreBasis ι hL hβ hh hb a).val =
      h.val * rootVec (leadOf a) * (h⁻¹).val := by
  rw [← fibreEquiv_apply, fibreBasis, Module.Basis.map_apply, Module.Basis.map_apply,
    LinearEquiv.apply_symm_apply, conjRoot_apply, rootBasis_apply]

/-- The basis of a fibre whose matrices are the root vectors. -/
def rootFibreBasis (ι : A ≃ₗ[ℂ] lie k n) (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    Module.Basis (lines L β) ℂ
      (space ((lie k n).subtype ∘ₗ ι.toLinearMap) (fun a => restrict L (weight k n a)) β) :=
  (rootBasis hL hβ).map (fibreEquiv ι L β).symm

theorem rootFibreBasis_apply (ι : A ≃ₗ[ℂ] lie k n) (hL : L.Standard)
    (hβ : β ∈ positiveWeights L) (a : lines L β) :
    ((lie k n).subtype ∘ₗ ι.toLinearMap) (rootFibreBasis ι hL hβ a).val = rootVec (leadOf a) := by
  rw [← fibreEquiv_apply, rootFibreBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    rootBasis_apply]

end Basis

section EvenCoordinates

variable {n : ℕ}

/-- The coordinates of the standard representation of `SO 2n` indexed by two copies
of the axes: `(false, p)` has weight `axis p` and `(true, p)` the opposite weight. -/
def evenCoord (n : ℕ) (x : Bool × Fin n) : Fin (size .even n) :=
  if x.1 then (low x.2).rev else low x.2

theorem evenCoord_val (x : Bool × Fin n) :
    (evenCoord n x).val = if x.1 then 2 * n - 1 - x.2.val else x.2.val := by
  obtain ⟨b, p⟩ := x
  cases b
  · rfl
  · have hp := p.2
    show (low (k := .even) p).rev.val = 2 * n - 1 - p.val
    rw [Fin.val_rev]
    show 2 * n - (p.val + 1) = 2 * n - 1 - p.val
    omega

theorem evenCoord_injective : Function.Injective (evenCoord n) := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  have h' := congrArg Fin.val h
  rw [evenCoord_val, evenCoord_val] at h'
  dsimp only at h'
  have hp := p.2
  have hp' := p'.2
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h'
  · exact Prod.ext rfl (Fin.ext (show p.val = p'.val by omega))
  · exact absurd h' (by omega)
  · exact absurd h' (by omega)
  · exact Prod.ext rfl (Fin.ext (show p.val = p'.val by omega))

theorem evenCoord_bijective : Function.Bijective (evenCoord n) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨evenCoord_injective, by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; rfl⟩

/-- The coordinates of `SO 2n` as an equivalence with two copies of the axes. -/
def evenEquiv (n : ℕ) : Bool × Fin n ≃ Fin (size .even n) :=
  Equiv.ofBijective _ evenCoord_bijective

theorem evenEquiv_apply (x : Bool × Fin n) : evenEquiv n x = evenCoord n x := rfl

theorem evenCoord_rev (x : Bool × Fin n) : (evenCoord n x).rev = evenCoord n (!x.1, x.2) := by
  obtain ⟨b, p⟩ := x
  apply Fin.ext
  rw [Fin.val_rev, evenCoord_val, evenCoord_val]
  have hp := p.2
  have hs : size .even n = 2 * n := rfl
  cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The middle exchange of `SO 2n` exchanges the two copies of the last axis. -/
theorem middle_evenCoord (x : Bool × Fin n) :
    middle .even n (evenCoord n x) = evenCoord n (PinnedRoot.swap x) := by
  obtain ⟨b, p⟩ := x
  have hp := p.2
  have hlt : n < size .even n := by show n < 2 * n; omega
  have hmid : middle .even n = Equiv.swap ⟨n - 1, by omega⟩ ⟨n, hlt⟩ := by
    simp only [middle, hlt, ↓reduceDIte]
  rw [hmid]
  by_cases hp1 : p.val + 1 = n
  · have hsw : PinnedRoot.swap (b, p) = (!b, p) := by simp [PinnedRoot.swap, hp1]
    have e1 : evenCoord n (false, p) = ⟨n - 1, by omega⟩ := Fin.ext (by
      rw [evenCoord_val]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have e2 : evenCoord n (true, p) = ⟨n, hlt⟩ := Fin.ext (by
      rw [evenCoord_val]; simp only [↓reduceIte]; omega)
    rw [hsw]
    cases b
    · rw [e1, Bool.not_false, e2, Equiv.swap_apply_left]
    · rw [e2, Bool.not_true, e1, Equiv.swap_apply_right]
  · have hsw : PinnedRoot.swap (b, p) = (b, p) := by simp [PinnedRoot.swap, hp1]
    rw [hsw]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro e
      have := congrArg Fin.val e
      rw [evenCoord_val] at this
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> omega
    · intro e
      have := congrArg Fin.val e
      rw [evenCoord_val] at this
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at this <;> omega

end EvenCoordinates

section Pinned

variable {k : Kind} {n : ℕ} {L : Levi k n} {β : Weight n} {G : Type} [Group G]
  [TopologicalSpace G] {ν : G →* ℂˣ} {A : WeilDeligneRepresentation.{0,0,v} ℂ G ν}
  {η : G →ₜ* ℂˣ}

/-- The pinned models of the fibres of a realization of the dual Lie algebra whose
diagram action is the differential of the diagram automorphism of the form. -/
theorem pinned_model (ι : A ≃ₗ[ℂ] lie k n)
    (D : ClassicalMatrix.Diagram L ((lie k n).subtype ∘ₗ ι.toLinearMap) (weight k n) η)
    {t : Twist} (ht : t.Fits L)
    (hD : ∀ g x, ((lie k n).subtype ∘ₗ ι.toLinearMap) (D.ρ g x) =
      if η g = 1 then ((lie k n).subtype ∘ₗ ι.toLinearMap) x
      else twistLie t (((lie k n).subtype ∘ₗ ι.toLinearMap) x))
    (hL : L.Standard) (hβ : β ∈ positiveWeights L) :
    SplitModel L β (D.pin β) ∨ UnitaryModel L η β (D.pin β) ∨ OrthogonalModel L η β (D.pin β) := by
  have hRinj : Function.Injective ((lie k n).subtype ∘ₗ ι.toLinearMap) :=
    Subtype.val_injective.comp ι.injective
  cases t with
  | split =>
    left
    refine ⟨ht, fun g x => ?_, ⟨rootFibreBasis ι hL hβ⟩⟩
    apply Subtype.ext
    apply hRinj
    show ((lie k n).subtype ∘ₗ ι.toLinearMap) (D.ρ g x.val) = _
    rw [hD]
    split_ifs <;> rfl
  | unitary =>
    right; left
    obtain ⟨hk, hgal⟩ := ht
    subst hk
    refine ⟨rfl, hgal, rootFibreBasis ι hL hβ, ((lie .linear n).subtype ∘ₗ ι.toLinearMap) ∘ₗ
      (ClassicalMatrix.fibre L ((lie .linear n).subtype ∘ₗ ι.toLinearMap) (weight .linear n)
        β).subtype, hRinj.comp Subtype.val_injective, ?_, ?_⟩
    · intro a i j hij ha
      show ((lie .linear n).subtype ∘ₗ ι.toLinearMap) (rootFibreBasis ι hL hβ a).val = _
      rw [rootFibreBasis_apply]
      have hl : leadOf a = (low i, low j) := lead_eq _ (by rw [ha]; exact leadPair_diff hij)
      rw [hl]
      simp only [rootVec, ↓reduceIte, sub_zero]
      rfl
    · intro g x
      show ((lie .linear n).subtype ∘ₗ ι.toLinearMap) (D.ρ g x.val) = _
      rw [hD]
      rfl
  | orthogonal =>
    right; right
    obtain ⟨hk, hgal⟩ := ht
    subst hk
    refine ⟨rfl, hgal, rootFibreBasis ι hL hβ,
      (Matrix.reindexLinearEquiv ℂ ℂ (evenEquiv n).symm (evenEquiv n).symm).toLinearMap ∘ₗ
      ((lie .even n).subtype ∘ₗ ι.toLinearMap) ∘ₗ
      (ClassicalMatrix.fibre L ((lie .even n).subtype ∘ₗ ι.toLinearMap) (weight .even n)
        β).subtype,
      (Matrix.reindexLinearEquiv ℂ ℂ _ _).injective.comp (hRinj.comp Subtype.val_injective),
      ?_, ?_⟩
    · intro a i j hij plus ha
      show Matrix.reindexLinearEquiv ℂ ℂ (evenEquiv n).symm (evenEquiv n).symm
        (((lie .even n).subtype ∘ₗ ι.toLinearMap) (rootFibreBasis ι hL hβ a).val) = _
      rw [rootFibreBasis_apply]
      have hl : leadOf a = (low i, evenCoord n (plus, j)) := by
        apply lead_eq
        rw [ha]
        cases plus
        · have e : root i j false = axis i - axis j := by simp [root, sub_eq_add_neg]
          rw [e]
          exact leadPair_diff hij
        · have e : root i j true = axis i + axis j := by simp [root]
          rw [e]
          exact leadPair_sum (by decide) hij
      rw [hl]
      have h1 : (low i : Fin (size .even n)) = evenCoord n (false, i) := rfl
      have h2 : (low i : Fin (size .even n)).rev = evenCoord n (true, i) := rfl
      have hne : Kind.even ≠ Kind.linear := by decide
      ext x y
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Equiv.symm_symm,
        Matrix.submatrix_apply, rootVec_apply, vector, Matrix.sub_apply, Matrix.single_apply,
        gramSign_of_ne_odd (show Kind.even ≠ .odd by decide), mul_one, evenEquiv_apply]
      simp only [h2, evenCoord_rev]
      simp only [h1, evenCoord_injective.eq_iff, hne, ne_eq, not_false_eq_true, true_and]
    · intro g x
      show Matrix.reindexLinearEquiv ℂ ℂ (evenEquiv n).symm (evenEquiv n).symm
        (((lie .even n).subtype ∘ₗ ι.toLinearMap) (D.ρ g x.val)) = _
      rw [hD]
      split_ifs
      · rfl
      · ext c d
        simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Equiv.symm_symm,
          Matrix.submatrix_apply, twistLie, PinnedRoot.orthogonal, Matrix.of_apply,
          evenEquiv_apply, middle_evenCoord]
        rfl

end Pinned

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
