import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! # The coprimality condition for the unit Hecke integral -/

namespace Langlands.KazhdanPatterson

/-- The least common multiple of the composite integers at most `r`. -/
def kpCompositeLCM (r : ℕ) : ℕ :=
  ((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬k.Prime)).lcm id

/-- Under the coprimality condition in Corollary 5.4, a block of size `l * m` at
most `r` with `m ∣ n` has either multiplicity one or degree one. -/
theorem multiplicity_or_degree_eq_one_of_coprime_kpCompositeLCM
    {n r l m : ℕ} (hcoprime : n.Coprime (kpCompositeLCM r))
    (hl : 0 < l) (hm : 0 < m) (hmn : m ∣ n) (hr : l * m ≤ r) :
    l = 1 ∨ m = 1 := by
  by_contra! h
  have hl' : 1 < l := by omega
  have hlm : 1 < l * m := lt_of_lt_of_le hl' (Nat.le_mul_of_pos_right l hm)
  have hmem : l * m ∈ (Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬k.Prime) :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hlm, Nat.not_prime_mul h.1 h.2⟩
  have hdvd : l * m ∣ kpCompositeLCM r := Finset.dvd_lcm hmem
  exact h.2 (Nat.eq_one_of_dvd_coprimes hcoprime hmn
    ((dvd_mul_left m l).trans hdvd))

end Langlands.KazhdanPatterson
