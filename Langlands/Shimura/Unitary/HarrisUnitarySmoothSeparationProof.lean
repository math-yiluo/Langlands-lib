import Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationReduction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessProof

/-!
# Separation of coboundaries for the smooth functions on a compact quotient of the norm-one group

`harrisUnitarySmoothSeparation` proves `HarrisUnitarySmoothSeparationStatement n I d`
(Borel–Wallach, Lemma VII.3.3, for the norm-one Harris group `G¹ = HarrisUnitaryGroup n I d`) for
every `n`, `I` and `d`. It applies the reduction `harrisUnitarySmoothSeparation_of_completeness`
to the completeness of the smooth functions on `Δ \ G¹` in the square means of all derivatives,
`harrisUnitarySmoothCompleteness`. See `HarrisUnitarySmoothSeparationProof.md`.
-/

namespace Langlands.Shimura

/-- Borel–Wallach, Lemma VII.3.3, for the norm-one Harris group: assume `1 < n`, let `Δ` be a
discrete subgroup of `G¹` with compact quotient, `(H j)` a Hilbert decomposition of a
square-integrable realization of `Δ \ G¹` into closed invariant subspaces and `p j` smooth
projections onto them. If `H^{q+1}(𝔤, K; S∞ ⊗ W)` is finite-dimensional, a cocycle of degree
`q + 1` whose projection by each `p j ⊗ 1` is the differential of a cochain of degree `q` is
itself the differential of a cochain of degree `q`. -/
theorem harrisUnitarySmoothSeparation (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    HarrisUnitarySmoothSeparationStatement n I d :=
  harrisUnitarySmoothSeparation_of_completeness (harrisUnitarySmoothCompleteness n I d)

end Langlands.Shimura
