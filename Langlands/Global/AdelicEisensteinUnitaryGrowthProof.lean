import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction

/-! # Uniform moderate growth of Eisenstein series on compact sets of unitary parameters -/

namespace Langlands.Global

/-- **Bernstein–Lapid, Corollary of §8.6, on compact sets of unitary parameters.** For
`φ ∈ A^2_P` and a pointwise continuation `(E, D)` of `E(φ, ·)` that is holomorphic on
`D ⊇ i𝔞_P^*`, the functions `E(i e(x))`, `x` in a compact set `C` of real coordinates, are
fixed by one open subgroup of `G(𝔸_f)` and satisfy, for every element of the enveloping
algebra, one bound of uniform moderate growth with one exponent. The proof applies the
reduction from the Fréchet meromorphic continuation to that continuation at universe `0`. -/
theorem eisensteinUnitaryUniformGrowth : EisensteinUnitaryUniformGrowthStatement :=
  eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation.{0}

end Langlands.Global
