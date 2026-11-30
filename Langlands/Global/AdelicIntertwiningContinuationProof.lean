import Langlands.Global.AdelicIntertwiningContinuationReduction
import Langlands.Global.AdelicIntertwiningFiniteSpanProof
import Langlands.Global.AdelicIntertwiningWeakContinuationProof

/-! # Meromorphic continuation of global intertwining operators

Bernstein–Lapid, Theorem 2.3 (3), number field case: for `φ ∈ 𝒜_P` and `w ∈ W(P, Q)`, the map
`λ ↦ M(w, λ)φ` takes values in a finite-dimensional space of automorphic forms on
`V(𝔸)M'(F) \ G(𝔸)` and continues meromorphically to `X^*(P) ⊗ ℂ`. This file proves the
Library statement `IntertwiningMeromorphicContinuationStatement`. -/

universe u

namespace Langlands.Global

/-- Meromorphic continuation of intertwining operators (Bernstein–Lapid, Theorem 2.3 (3),
number field case): a proof of `IntertwiningMeromorphicContinuationStatement`.

`intertwiningMeromorphicContinuationReduction` derives the statement from the finiteness of
intertwining operators (Bernstein–Lapid §8.2), proved as `intertwiningFiniteSpan`, and from the
meromorphic continuation in the topology of pointwise convergence (Bernstein–Lapid §8.5),
proved as `intertwiningWeakMeromorphicContinuation`. -/
theorem intertwiningMeromorphicContinuation :
    IntertwiningMeromorphicContinuationStatement.{u} :=
  intertwiningMeromorphicContinuationReduction intertwiningFiniteSpan
    intertwiningWeakMeromorphicContinuation

end Langlands.Global
