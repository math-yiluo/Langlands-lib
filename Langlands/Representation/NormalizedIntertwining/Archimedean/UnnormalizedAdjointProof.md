# Proof of the archimedean unnormalized adjoint identity

`unnormalizedAdjoint` proves `UnnormalizedAdjointStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`; its page states every
hypothesis and convention). In prose: for `F = ℝ` and `F = ℂ`, irreducible admissible blocks
`π_i` of `GL_{N_i}(F)` with invariant positive Hermitian forms `h_i` that are skew under
`𝔤𝔩_{N_i}(F)`, a permutation `σ` of the blocks, the sesquilinear pairings `H₀`, `H` of the
compact pictures built from the `h_i`, and a Haar measure on `K = O(N)` or `U(N)`, there is a
real `c` such that for every `s` with `c < Re(s_i − s_j)` on the inversions of `σ`, every
intertwining integral `A` for `σ` at `s` and `A'` for `σ⁻¹` at `−σs̄`, and all `K`-finite `f`,
`g` whose slices at points of `K` lie in the algebraic tensor products of the `K`-finite
vectors,
`∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(w_{σ⁻¹} w_σ k)) dk`.

## The proof

The proof is a composition of four theorems of the Library; it adds no mathematics of its own.

1. `Langlands.RealReductive.unitaryGlobalization` (module
   `Langlands.Representation.RealReductive.UnitaryGlobalizationProof`) proves
   `UnitaryGlobalizationStatement`: an admissible `(𝔤_ℂ, K)`-module with a positive definite
   `K`-invariant Hermitian form that is skew under `𝔤` has a unitary globalization, unique up to
   a unitary isomorphism compatible with the embeddings.
2. `Langlands.RealReductive.analyticMatrixCoefficient` (module
   `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientProof`) proves
   `AnalyticMatrixCoefficientStatement`, the analyticity and determination of `K`-finite,
   `Z(𝔤_ℂ)`-finite matrix coefficients.
3. `blockMatrixCoefficientReduction` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReductionProof`)
   proves `BlockMatrixCoefficientReductionStatement`: the two statements above, taken at the
   universe levels of the general linear groups (`UnitaryGlobalizationStatement.{0, 0, 0}` and
   `AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}`), imply `BlockMatrixCoefficientStatement`,
   the matrix coefficients of the blocks of `GL_n(ℝ)` and `GL_n(ℂ)` with invariant positive
   forms. The first two theorems are universe-polymorphic, and Lean instantiates them at these
   levels.
4. `unnormalizedAdjointReduction` (module
   `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointReductionProof`)
   proves `UnnormalizedAdjointReductionStatement`:
   `BlockMatrixCoefficientStatement → UnnormalizedAdjointStatement`.

So `unnormalizedAdjoint` is
`unnormalizedAdjointReduction (blockMatrixCoefficientReduction unitaryGlobalization analyticMatrixCoefficient)`.
The pages of the four modules describe their proofs. The theorem depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
  §I.1 (4), printed pp. 607–608, state the adjoint property of the normalized intertwining
  operators, with `N = r⁻¹ M`, and call it immediate. The statement proved here is the
  corresponding identity for the unnormalized integrals on a cone of convergence. The route
  through the block matrix coefficients is that of the Lean modules listed above; the page of
  `UnnormalizedAdjointReductionProof` gives the sources of that step.
- The sources of the unitary globalization theorem and of the determination of matrix
  coefficients are given on the pages of `UnitaryGlobalizationProof` and
  `AnalyticMatrixCoefficientProof`.
