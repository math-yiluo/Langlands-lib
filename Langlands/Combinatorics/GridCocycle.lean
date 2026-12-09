import Langlands.MathlibBase

/-! # Cocycles on the adjacency structure of the integer grid

Two points `k, k'` of the grid `ℤ^J` (`J` finite) are adjacent when `|k j - k' j| ≤ 1` for
every `j`. A family `γ k k'` of elements of a group, indexed by adjacent pairs, is a cocycle
when `γ k k'' = γ k k' * γ k' k''` for every pairwise adjacent triple. Every such cocycle is
a coboundary: `γ k k' = (β k)⁻¹ * β k'` for a function `β` on the grid.

This is the vanishing of the first Čech cohomology with constant coefficients of the cover
of `ℝ^J` by the open cubes of side slightly larger than `1` centred at the grid points, whose
nerve is contractible; the proof is purely combinatorial. -/

set_option autoImplicit false

namespace Langlands.Combinatorics.GridCocycle

variable {J : Type*}

/-- Two grid points are adjacent when all their coordinates differ by at most one. -/
def Adj (k k' : J → ℤ) : Prop :=
  ∀ j, |k j - k' j| ≤ 1

/-- Move every coordinate one step towards zero. -/
def step (k : J → ℤ) : J → ℤ :=
  fun j => k j - Int.sign (k j)

/-- The `ℓ¹` norm of a grid point. -/
def size [Fintype J] (k : J → ℤ) : ℕ :=
  ∑ j, (k j).natAbs

/-- `m` is obtained from `k` by moving some coordinates one step towards zero. -/
def Below (m k : J → ℤ) : Prop :=
  ∀ j, m j = k j ∨ m j = step k j

theorem sign_cases (x : ℤ) :
    (0 < x ∧ x.sign = 1) ∨ (x = 0 ∧ x.sign = 0) ∨ (x < 0 ∧ x.sign = -1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inr (Or.inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩)
  · exact Or.inr (Or.inl ⟨h, by rw [h, Int.sign_zero]⟩)
  · exact Or.inl ⟨h, Int.sign_eq_one_of_pos h⟩

theorem natAbs_sub_sign (x : ℤ) : (x - x.sign).natAbs = x.natAbs - 1 := by
  rcases sign_cases x with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ <;> rw [hs] <;> omega

theorem adj_refl (k : J → ℤ) : Adj k k := fun j => by simp

theorem adj_symm {k k' : J → ℤ} (h : Adj k k') : Adj k' k := fun j => by
  rw [abs_sub_comm]
  exact h j

theorem step_zero : step (0 : J → ℤ) = 0 := by
  funext j
  simp [step]

theorem below_self (k : J → ℤ) : Below k k := fun _ => Or.inl rfl

theorem step_below (k : J → ℤ) : Below (step k) k := fun _ => Or.inr rfl

theorem adj_of_below {m k : J → ℤ} (h : Below m k) : Adj m k := by
  intro j
  rw [abs_le]
  rcases h j with h | h
  · rw [h]
    omega
  · rw [h, step]
    rcases sign_cases (k j) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega

theorem below_step_of_below {m k : J → ℤ} (h : Below m k) : Below (step k) m := by
  intro j
  rcases h j with h | h
  · right
    simp only [step, h]
  · left
    exact h.symm

theorem eq_zero_of_below_zero {m : J → ℤ} (h : Below m 0) : m = 0 := by
  funext j
  rcases h j with h | h
  · exact h
  · rw [h, step_zero]

theorem size_lt_of_below [Fintype J] {m k : J → ℤ} (h : Below m k) (hne : m ≠ k) :
    size m < size k := by
  unfold size
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ k j := not_forall.mp fun h' => hne (funext h')
  apply Finset.sum_lt_sum
  · intro i _
    rcases h i with h | h
    · rw [h]
    · rw [h, step, natAbs_sub_sign]
      omega
  · refine ⟨j, Finset.mem_univ j, ?_⟩
    rcases h j with h | h
    · exact absurd h hj
    · rw [h, step, natAbs_sub_sign]
      have : k j ≠ 0 := by
        intro h0
        apply hj
        rw [h, step, h0, Int.sign_zero, sub_zero]
      omega

theorem size_step_lt [Fintype J] {k : J → ℤ} (hk : k ≠ 0) : size (step k) < size k := by
  refine size_lt_of_below (step_below k) fun h => hk ?_
  funext j
  have hj := congrFun h j
  simp only [step] at hj
  rcases sign_cases (k j) with ⟨_, hs⟩ | ⟨h0, _⟩ | ⟨_, hs⟩
  · rw [hs] at hj
    omega
  · exact h0
  · rw [hs] at hj
    omega

variable {G : Type*} [Group G]

/-- The cocycle condition on pairwise adjacent triples. -/
def IsCocycle (γ : (J → ℤ) → (J → ℤ) → G) : Prop :=
  ∀ k k' k'', Adj k k' → Adj k' k'' → Adj k k'' → γ k k'' = γ k k' * γ k' k''

theorem IsCocycle.self_eq_one {γ : (J → ℤ) → (J → ℤ) → G} (hγ : IsCocycle γ) (k : J → ℤ) :
    γ k k = 1 := by
  have h := hγ k k k (adj_refl k) (adj_refl k) (adj_refl k)
  exact left_eq_mul.mp h

theorem IsCocycle.inv_eq {γ : (J → ℤ) → (J → ℤ) → G} (hγ : IsCocycle γ) {k k' : J → ℤ}
    (h : Adj k k') : (γ k k')⁻¹ = γ k' k := by
  have e := hγ k k' k h (adj_symm h) (adj_refl k)
  rw [hγ.self_eq_one] at e
  exact inv_eq_of_mul_eq_one_right e.symm

variable [Fintype J]

/-- The potential of `γ`: the product of the values of `γ` along the path from `0` to `k`
obtained by reversing repeated applications of `step`. -/
noncomputable def potential (γ : (J → ℤ) → (J → ℤ) → G) (k : J → ℤ) : G :=
  open Classical in
  if _hk : k = 0 then 1 else potential γ (step k) * γ (step k) k
termination_by size k
decreasing_by exact size_step_lt ‹_›

theorem potential_eq (γ : (J → ℤ) → (J → ℤ) → G) {k : J → ℤ} (hk : k ≠ 0) :
    potential γ k = potential γ (step k) * γ (step k) k := by
  rw [potential]
  simp only [hk, ↓reduceDIte]

theorem IsCocycle.eq_potential_of_below {γ : (J → ℤ) → (J → ℤ) → G} (hγ : IsCocycle γ)
    (n : ℕ) : ∀ k : J → ℤ, size k = n → ∀ m, Below m k →
      γ m k = (potential γ m)⁻¹ * potential γ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk m hm
    by_cases hmk : m = k
    · subst hmk
      rw [hγ.self_eq_one, inv_mul_cancel]
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hmk (eq_zero_of_below_zero hm)
    have hsm : size m < n := hk ▸ size_lt_of_below hm hmk
    have e1 := ih (size m) hsm m rfl (step k) (below_step_of_below hm)
    have e := hγ (step k) m k (adj_of_below (below_step_of_below hm)) (adj_of_below hm)
      (adj_of_below (step_below k))
    rw [potential_eq γ hk0, e, e1]
    group

/-- The grid point whose coordinates are those of `k` or `k'` of smaller absolute value. -/
def meet (k k' : J → ℤ) : J → ℤ :=
  fun j => if (k j).natAbs ≤ (k' j).natAbs then k j else k' j

omit [Fintype J] in
theorem below_meet_left {k k' : J → ℤ} (h : Adj k k') : Below (meet k k') k := by
  intro j
  have hj := abs_le.mp (h j)
  unfold meet step
  split_ifs with hle
  · exact Or.inl rfl
  · right
    rcases sign_cases (k j) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega

omit [Fintype J] in
theorem below_meet_right {k k' : J → ℤ} (h : Adj k k') : Below (meet k k') k' := by
  intro j
  have hj := abs_le.mp (h j)
  unfold meet step
  split_ifs with hle
  · rcases sign_cases (k' j) with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs]
    · by_cases hkk : k j = k' j
      · exact Or.inl hkk
      · right; omega
    · left; omega
    · by_cases hkk : k j = k' j
      · exact Or.inl hkk
      · right; omega
  · exact Or.inl rfl

/-- **Grid cocycles are coboundaries.** A cocycle on the pairwise adjacent triples of the
grid `ℤ^J` is the coboundary of a function on the grid. -/
theorem IsCocycle.exists_eq_inv_mul {γ : (J → ℤ) → (J → ℤ) → G} (hγ : IsCocycle γ) :
    ∃ β : (J → ℤ) → G, ∀ k k', Adj k k' → γ k k' = (β k)⁻¹ * β k' := by
  refine ⟨potential γ, fun k k' h => ?_⟩
  have h1 := below_meet_left h
  have h2 := below_meet_right h
  rw [hγ k (meet k k') k' (adj_symm (adj_of_below h1)) (adj_of_below h2) h,
    ← hγ.inv_eq (adj_of_below h1), hγ.eq_potential_of_below _ k rfl _ h1,
    hγ.eq_potential_of_below _ k' rfl _ h2]
  group

end Langlands.Combinatorics.GridCocycle
