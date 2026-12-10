import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof
import Langlands.Representation.RealReductive.UnitaryGlobalizationProof
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof

/-!
# Proof of the archimedean unnormalized adjoint identity

`unnormalizedAdjoint` proves `UnnormalizedAdjointStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`), the adjoint
identity of the unnormalized intertwining integrals of `GL_N(ℝ)` and `GL_N(ℂ)` on a cone.
It composes three proved implications: Harish-Chandra's unitary globalization theorem
(`Langlands.RealReductive.unitaryGlobalization`) and the determination of `K`-finite,
`Z(𝔤_ℂ)`-finite matrix coefficients (`Langlands.RealReductive.analyticMatrixCoefficient`) give
the matrix coefficients of the blocks through `blockMatrixCoefficientReduction`, and these give
the adjoint identity through `unnormalizedAdjointReduction`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- **Adjoint identity of the archimedean unnormalized intertwining integrals.** For `F = ℝ`
and `F = ℂ`, blocks with invariant positive forms and a permutation `σ` of the blocks, there is
a cone `c < Re(s_i − s_j)` (on the inversions of `σ`) on which every intertwining integral `A`
for `σ` at `s` and `A'` for `σ⁻¹` at `−σs̄` satisfy
`∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(w_{σ⁻¹} w_σ k)) dk` for all `K`-finite `f`, `g`
with slices in the tensor products of the `K`-finite vectors. -/
theorem unnormalizedAdjoint : UnnormalizedAdjointStatement :=
  unnormalizedAdjointReduction
    (blockMatrixCoefficientReduction Langlands.RealReductive.unitaryGlobalization
      Langlands.RealReductive.analyticMatrixCoefficient)

end Langlands.NormalizedIntertwining.Archimedean
