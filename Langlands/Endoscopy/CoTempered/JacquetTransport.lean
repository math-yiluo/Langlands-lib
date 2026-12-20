import Langlands.Endoscopy.CoTempered.JacquetBlocks

/-! # Transport of block data through ascending tempered derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Multiset
universe w v
variable {W : Type w}

namespace DerivativeSystem
variable (S : DerivativeSystem.{w,v} W)

/-- Co-tempered generator value attached to a tempered dual by Lemma 7.1.2.
Used only on blocks of `S.param σ`. -/
def cotValue (σ : S.Rep) (c : W) (e : ℕ) : ℂ :=
  correction (S.param σ) c e * S.gen σ c e

/-- Full derivatives at lengths `d, d+2, …, d+2k` in this order. The index zero
already takes one derivative. -/
def ascend (ρ : W) (d : ℕ) (σ : S.Rep) : ℕ → Option S.Rep
  | 0 => S.deriv ρ d σ
  | k+1 => (ascend ρ d σ k).bind (S.deriv ρ (d + 2*(k+1)))

/-- The tempered odd-multiplicity conclusion of Theorem C.4.4(1). `prev` is the
derivative of order `m-1` at the indicated class and length. -/
def OddRule [DecidableEq W] (prev : W → ℕ → S.Rep → Option S.Rep) : Prop :=
  ∀ (σ : S.Rep) (ρ : W) (d : ℕ), 2 ≤ d →
    let m := (S.param σ).count (ρ,d)
    0 < m → Odd m → S.deriv ρ d σ = none →
    ∃ σ', prev ρ d σ = some σ' ∧
      S.param σ' = JacquetBlocks.residualB (S.param σ) ρ d m ∧
      ∀ c e, (c,e) ∈ S.param σ' → S.gen σ' c e = S.gen σ c e

end DerivativeSystem

namespace JacquetBlocks
variable [DecidableEq W]

/-- Character on a block of the smaller parameter in §7.4, including a possible
collision at `d-2`. The tests concern lengths before lowering. -/
def shifted (p : W → ℕ → ℂ) (ρ : W) (d t : ℕ) (c : W) (e : ℕ) : ℂ :=
  if c = ρ ∧ d ≤ e+2 ∧ e+2 ≤ t ∧ (e+2) % 2 = d % 2 then p ρ (e+2) else p c e

variable {φ : Multiset (W × ℕ)} {ρ : W} {d t m : ℕ}

/-- Lowering the whole bottom multiplicity is the first stage, also when the two
endpoints coincide. -/
theorem first_lowering (hm : φ.count (ρ,d) = m) (hp : 0 < m) :
    lowerBlocks ρ d φ = residualA φ ρ d d m := by
  have h : removedA ρ d d m = replicate m (ρ,d) := by
    unfold removedA
    rw [add_comm, singleton_add, ← replicate_succ, Nat.sub_add_cancel hp]
  rw [residualA, h, ← hm, ← filter_eq', sub_filter_eq_filter_not]
  unfold lowerBlocks added
  congr! 8

/-- The next length is unchanged in multiplicity and the preceding one is empty. -/
theorem next_counts (hm : φ.count (ρ,d) = m) (hp : 0 < m)
    (hd : 2 ≤ d) (hle : d ≤ t) (ht : d ≠ t → φ.count (ρ,t) = 1) :
    (ρ,t) ∉ residualA φ ρ d t m ∧
      (residualA φ ρ d t m).count (ρ,t+2) = φ.count (ρ,t+2) := by
  constructor
  · rw [mem_residualA hm hp ht]
    simp only [ne_eq, not_true_eq_false, and_false, false_or, Prod.mk.injEq]
    omega
  · have h₁ : d ≠ t + 2 := by omega
    have h₂ : d - 2 ≠ t + 2 := by omega
    unfold residualA added removedA
    split <;> simp [count_sub, count_replicate, h₁, h₂]

/-- Lower the next single copy, filling the gap at `t`. -/
theorem next_lowering (hm : φ.count (ρ,d) = m) (hp : 0 < m)
    (hd : 2 ≤ d) (hle : d ≤ t) (ht : d ≠ t → φ.count (ρ,t) = 1)
    (hn : φ.count (ρ,t+2) = 1) :
    lowerBlocks ρ (t+2) (residualA φ ρ d t m) = residualA φ ρ d (t+2) m := by
  have hc := (next_counts hm hp hd hle ht).2.trans hn
  have ht' : (ρ,t) ∈ φ := by
    rw [← count_pos]
    by_cases h : d = t
    · rwa [← h, hm]
    · rw [ht h]; decide
  have hn' : (ρ,t+2) ∈ φ := count_pos.mp (by omega)
  have h₁ := balanceA hc (count_pos.mp (by omega : 0 <
    (residualA φ ρ d t m).count (ρ,t+2)))
  have h₂ := balanceA hm ht'
  have h₃ := balanceA hm hn'
  have hgt : 2 < t+2 := by omega
  simp only [removedA, added, hgt, ite_true, Nat.add_sub_cancel,
    Nat.sub_self, replicate_zero, zero_add, replicate_one] at h₁
  rw [first_lowering hc (by decide)]
  apply add_right_cancel (b := removedA ρ d (t+2) m)
  rw [h₃, ← h₂]
  unfold removedA
  rw [add_comm (replicate (m-1) (ρ,d)), ← add_assoc, h₁]
  ac_rfl

/-- The two cases have the same effect on the correction of Lemma 7.1.2.
When `d=2`, the deleted copies matter only over `ρ`, whose lengths are even. -/
theorem correction_balance {ψ : Multiset (W × ℕ)} {c : W} {e k : ℕ}
    (h : (ψ.map Prod.fst) + replicate k ρ = (φ.map Prod.fst) + (added ρ d k).map Prod.fst)
    (hd : 2 ≤ d) (hpar : d = 2 → c = ρ → Even e) :
    correction ψ c e = correction φ c e := by
  by_cases he : Even e
  · simp [correction, he]
  have hb : baseCount ψ c = baseCount φ c := by
    unfold baseCount
    by_cases hgt : 2 < d
    · simp only [added, hgt, ite_true, map_replicate, add_left_inj] at h
      rw [h]
    · have hne : ρ ≠ c := fun heq => he (hpar (by omega) heq.symm)
      have hcount := congrArg (count c) h
      simp only [added, hgt, ite_false, map_zero, add_zero, count_add,
        count_replicate, hne, ite_false] at hcount
      convert hcount using 1 <;> congr!
  simp [correction, hb]

theorem correction_residualA (hm : φ.count (ρ,d) = m) (hp : 0 < m) (ht : (ρ,t) ∈ φ)
    (hd : 2 ≤ d) {c : W} {e : ℕ} (hpar : d = 2 → c = ρ → Even e) :
    correction (residualA φ ρ d t m) c e = correction φ c e := by
  apply correction_balance (k := m) _ hd hpar
  have h := congrArg (map Prod.fst) (balanceA hm ht)
  simpa only [map_add, removedA, map_singleton, map_replicate,
    show replicate (m-1) ρ + {ρ} = replicate m ρ by
      rw [add_comm, singleton_add, ← replicate_succ, Nat.sub_add_cancel hp]] using h

theorem correction_residualB (hm : φ.count (ρ,d) = m) (hd : 2 ≤ d)
    {c : W} {e : ℕ} (hpar : d = 2 → c = ρ → Even e) :
    correction (residualB φ ρ d m) c e = correction φ c e := by
  apply correction_balance (k := m-1) _ hd hpar
  simpa only [map_add, map_replicate] using congrArg (map Prod.fst) (balanceB hm)

end JacquetBlocks
end Langlands.Endoscopy.CoTempered
