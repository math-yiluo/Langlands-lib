import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # The two co-tempered Jordan block removals of AGIKMS §§7.4–7.5 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

universe u
variable {W : Type u} [DecidableEq W]

/-- The sign in the comparison of (⋆) for lengths `n = 2α+1`, `d = 2x+1`, `t = 2y+1`. -/
def jacquetSign (b ρ : W) (n d t : ℕ) : ℂ :=
  if b = ρ ∧ d ≤ n ∧ n < t ∧ n % 2 = d % 2 then -1 else 1

namespace JacquetBlocks
open Multiset

/-- The dimension of the standard representation, given the dimensions of the Weil classes. -/
def dim (w : W → ℕ) (φ : Multiset (W × ℕ)) : ℕ :=
  (φ.map fun j => w j.1 * j.2).sum

/-- The formal block of length zero is omitted. -/
def added (ρ : W) (d k : ℕ) : Multiset (W × ℕ) :=
  if 2 < d then replicate k (ρ, d - 2) else 0

/-- The removed multiset in (a). When `d = t`, the singleton removes the last copy. -/
def removedA (ρ : W) (d t m : ℕ) : Multiset (W × ℕ) :=
  replicate (m - 1) (ρ, d) + {(ρ, t)}

/-- In (a) all `m` copies move down, and each block above moves down once. -/
def residualA (φ : Multiset (W × ℕ)) (ρ : W) (d t m : ℕ) : Multiset (W × ℕ) :=
  φ - removedA ρ d t m + added ρ d m

/-- In (b) a copy of length `d` stays in place. -/
def residualB (φ : Multiset (W × ℕ)) (ρ : W) (d m : ℕ) : Multiset (W × ℕ) :=
  φ - replicate (m - 1) (ρ, d) + added ρ d (m - 1)

variable {φ : Multiset (W × ℕ)} {ρ : W} {d t m : ℕ}

theorem removedA_le (hm : φ.count (ρ,d) = m) (ht : (ρ,t) ∈ φ) :
    removedA ρ d t m ≤ φ := by
  rw [le_iff_count]
  intro j
  have := count_pos.mpr ht
  simp only [removedA, count_add, count_replicate, count_singleton]
  split_ifs with h h' h''
  · subst j
    have heq := snd_eq_of_pair_eq h'
    subst t
    omega
  · subst j
    omega
  · subst j
    omega
  · omega

theorem balanceA (hm : φ.count (ρ,d) = m) (ht : (ρ,t) ∈ φ) :
    residualA φ ρ d t m + removedA ρ d t m = φ + added ρ d m := by
  rw [residualA, add_right_comm, tsub_add_cancel_of_le (removedA_le hm ht)]

theorem balanceB (hm : φ.count (ρ,d) = m) :
    residualB φ ρ d m + replicate (m - 1) (ρ,d) = φ + added ρ d (m - 1) := by
  rw [residualB, add_right_comm, tsub_add_cancel_of_le]
  exact le_count_iff_replicate_le.mp (by omega)

omit [DecidableEq W] in
theorem mem_added {j : W × ℕ} {k : ℕ} (hk : 0 < k) :
    j ∈ added ρ d k ↔ 2 < d ∧ j = (ρ,d-2) := by
  by_cases h : 2 < d <;> simp [added, h, mem_replicate, hk.ne']

theorem mem_residualA (hm : φ.count (ρ,d) = m) (hp : 0 < m)
    (ht : d ≠ t → φ.count (ρ,t) = 1) {j : W × ℕ} :
    j ∈ residualA φ ρ d t m ↔
      (j ∈ φ ∧ j ≠ (ρ,t)) ∨ (2 < d ∧ j = (ρ,d-2)) := by
  rw [residualA, mem_add, mem_added hp]
  apply or_congr_left'
  rw [← count_pos, count_sub, ← count_pos]
  simp only [removedA, count_add, count_replicate, count_singleton]
  by_cases hd : j = (ρ,d)
  · subst j
    by_cases he : d = t
    · subst t
      simp [hm]; omega
    · simp [he, hm]
  · by_cases he : j = (ρ,t)
    · subst j
      have hne : d ≠ t := fun h => hd (by rw [h])
      simp [Ne.symm hd, ht hne]
    · simp [Ne.symm hd, he]

theorem mem_residualB (hm : φ.count (ρ,d) = m)
    (hl : 2 < d → (ρ,d-2) ∈ φ) {j : W × ℕ} :
    j ∈ residualB φ ρ d m ↔ j ∈ φ := by
  rw [residualB, mem_add]
  have h : j ∈ φ - replicate (m-1) (ρ,d) ↔ j ∈ φ := by
    rw [← count_pos, count_sub, ← count_pos, count_replicate]
    split_ifs with he
    · subst j
      omega
    · omega
  rw [h, or_iff_left_iff_imp]
  unfold added
  split_ifs with he
  · intro hj
    rw [(mem_replicate.mp hj).2]
    exact hl he
  · simp

omit [DecidableEq W] in
theorem dim_add (w : W → ℕ) (φ ψ : Multiset (W × ℕ)) :
    dim w (φ + ψ) = dim w φ + dim w ψ := by simp [dim]

omit [DecidableEq W] in
theorem dim_replicate (w : W → ℕ) (ρ : W) (d k : ℕ) :
    dim w (replicate k (ρ,d)) = k * (w ρ * d) := by simp [dim]

omit [DecidableEq W] in
theorem dim_added (w : W → ℕ) (ρ : W) (d k : ℕ) :
    dim w (added ρ d k) = k * (w ρ * (d-2)) := by
  by_cases h : 2 < d
  · simp [added, h, dim_replicate]
  · simp [added, h, show d - 2 = 0 by omega, dim]

theorem dim_residualA (w : W → ℕ) (hm : φ.count (ρ,d) = m) (hp : 0 < m)
    (hd : 2 ≤ d) (ht : (ρ,t) ∈ φ) (hle : d ≤ t) (hpar : d % 2 = t % 2) :
    dim w φ = dim w (residualA φ ρ d t m) + 2 * w ρ * (m + (t-d)/2) := by
  have h := congrArg (dim w) (balanceA hm ht)
  rw [dim_add, removedA, dim_add, dim_replicate, dim_add, dim_added,
    show dim w {(ρ,t)} = w ρ * t by simp [dim]] at h
  have eq : (m-1) * (w ρ * d) + w ρ * t =
      2 * w ρ * (m + (t-d)/2) + m * (w ρ * (d-2)) := by
    generalize he : (t-d)/2 = k
    have : t = d + 2*k := by omega
    rw [this]
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨d',rfl⟩ : ∃ l, d = l+2 := ⟨d-2,by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

theorem dim_residualB (w : W → ℕ) (hm : φ.count (ρ,d) = m) (hd : 2 ≤ d) :
    dim w φ = dim w (residualB φ ρ d m) + 2 * w ρ * (m-1) := by
  have h := congrArg (dim w) (balanceB hm)
  rw [dim_add, dim_replicate, dim_add, dim_added] at h
  have eq : (m-1) * (w ρ * d) = 2 * w ρ * (m-1) + (m-1) * (w ρ * (d-2)) := by
    obtain ⟨d',rfl⟩ : ∃ l, d = l+2 := ⟨d-2,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  omega

theorem lt_residualA (w : W → ℕ) (hw : 0 < w ρ) (hm : φ.count (ρ,d) = m) (hp : 0 < m)
    (hd : 2 ≤ d) (ht : (ρ,t) ∈ φ) (hle : d ≤ t) (hpar : d % 2 = t % 2) :
    dim w (residualA φ ρ d t m) < dim w φ := by
  rw [dim_residualA w hm hp hd ht hle hpar]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem lt_residualB (w : W → ℕ) (hw : 0 < w ρ) (hm : φ.count (ρ,d) = m) (hp : 1 < m)
    (hd : 2 ≤ d) : dim w (residualB φ ρ d m) < dim w φ := by
  rw [dim_residualB w hm hd]
  have : 0 < m - 1 := by omega
  exact Nat.lt_add_of_pos_right (by positivity)

end JacquetBlocks
end Langlands.Endoscopy.CoTempered
