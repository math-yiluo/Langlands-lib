import Langlands.Covering.GenuineBorelConstantTerm

/-! # Continuity of the Weyl inversion matrix -/

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic

variable {r : ℕ}

/-- The matrix with entries `Y` at the inversions of `w⁻¹` and `0` elsewhere depends continuously
on `Y`. -/
theorem continuous_weylInversionMatrix {R : Type*} [Zero R] [TopologicalSpace R]
    (w : Equiv.Perm (Fin r)) :
    Continuous fun Y : permutationInversions r w⁻¹ → R => weylInversionMatrix w Y := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun Y : permutationInversions r w⁻¹ → R =>
    if h : (i, j) ∈ permutationInversions r w⁻¹ then Y ⟨(i, j), h⟩ else 0
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

end Langlands.KazhdanPatterson
