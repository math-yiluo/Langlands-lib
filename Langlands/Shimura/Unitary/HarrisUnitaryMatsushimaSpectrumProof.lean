import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaReduction
import Langlands.Shimura.Unitary.HarrisUnitarySmoothProjection
import Langlands.Shimura.Unitary.HarrisUnitaryHarishChandraProof
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCohomologyFinite
import Langlands.Shimura.Unitary.HarrisUnitarySmoothCompletenessProof
import Langlands.Shimura.Unitary.HarrisUnitarySmoothSeparationReduction

/-!
# Matsushima's decomposition for the norm-one unitary group

`harrisUnitaryMatsushimaSpectrum` proves `HarrisUnitaryMatsushimaSpectrumStatement`: for
`1 < n` and a discrete cocompact subgroup `Δ` of the norm-one group, the square-integrable
functions on `Δ \ G¹` are a Hilbert sum of irreducible closed invariant subspaces, and the
relative Lie algebra cohomology of the smooth functions with coefficients in a
finite-dimensional module is the direct sum of the relative cohomologies of the compact-finite
constituents of those summands. This is the form of Matsushima's decomposition with
finite-dimensional coefficient modules of the group, Borel–Wallach VII.5.1(1)–(3) and
Theorem VII.5.2(2); its algebraic direct sum is obtained by the argument of the proof of
Theorem VII.3.2 and Lemma VII.3.3.

The proof applies the reduction `harrisUnitaryMatsushimaSpectrum_of_inputs` to the proofs of its
four analytic inputs: smooth orthogonal projections, Harish-Chandra's theorem for the summands,
finiteness of the smooth cohomology and separation of coboundaries.
-/

namespace Langlands.Shimura

/-- **Matsushima's decomposition** with finite-dimensional coefficients of the group
(Borel–Wallach, VII.5.1–5.2) for a discrete cocompact subgroup of the norm-one group
`HarrisUnitaryGroup n I d`, `1 < n`. -/
theorem harrisUnitaryMatsushimaSpectrum (n : ℕ) (I : Type) [Fintype I] [DecidableEq I]
    (d : I) : HarrisUnitaryMatsushimaSpectrumStatement n I d :=
  harrisUnitaryMatsushimaSpectrum_of_inputs
    (harrisUnitarySmoothProjection_preservesSmooth n I d)
    (harrisUnitaryHarishChandra n I d)
    (harrisUnitarySmoothCohomologyFinite n I d)
    (harrisUnitarySmoothSeparation_of_completeness (harrisUnitarySmoothCompleteness n I d))

end Langlands.Shimura
