import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat

/-! # An alternating sum over the subsets of a cycle

For `m > 0`, a set `t` of residues modulo `m` and `s ∈ t`, the cyclic gap of `t` at `s`
(`cyclicGap`) is the least `k > 0` with `s + k ≡ s'` modulo `m` for some `s' ∈ t`. For a real
`Q > 1` write `[g] = ∏_{k=1}^{g} (Q^k - 1)` (`unnormalizedQFactorial`). This module states the
identity

  `∑_{∅ ≠ t ⊆ {0, …, m-1}} (-1)^{|t|-1} ∏_{s ∈ t} [gap_t(s)]⁻¹ = (-1)^{m-1} / (Q^m - 1)`

(`CyclicGapIdentityStatement`). The module states the proposition and does not prove it.
-/

noncomputable section

open Finset

namespace Langlands.Combinatorics

/-- The cyclic gap of a set `t` of residues modulo `m` at `s`: the least `k > 0` such that
`(s + k) % m ∈ t`. For `t ⊆ {0, …, m-1}` and `s ∈ t` it lies between `1` and `m`. -/
def cyclicGap (m : ℕ) (t : Finset ℕ) (s : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ (s + k) % m ∈ t}

/-- The product `∏_{k=1}^{g} (Q^k - 1)`, which is `(Q - 1)^g` times the `Q`-factorial of `g`. -/
def unnormalizedQFactorial (Q : ℝ) (g : ℕ) : ℝ :=
  ∏ k ∈ Icc 1 g, (Q ^ k - 1)

/-- **An alternating sum over the subsets of a cycle.** For `m > 0` and a real `Q > 1`, the sum
over the nonempty subsets `t` of `{0, …, m-1}` of `(-1)^{|t|-1}` times the product over `s ∈ t`
of the inverse of `∏_{k=1}^{gap_t(s)} (Q^k - 1)` equals `(-1)^{m-1} / (Q^m - 1)`. -/
def CyclicGapIdentityStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ Q : ℝ, 1 < Q →
    ∑ t ∈ (range m).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (t.card - 1) * ∏ s ∈ t, (unnormalizedQFactorial Q (cyclicGap m t s))⁻¹ =
      (-1 : ℝ) ^ (m - 1) / (Q ^ m - 1)

end Langlands.Combinatorics
