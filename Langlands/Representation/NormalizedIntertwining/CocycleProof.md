# The cocycle relation of the normalized intertwining operators (proof)

The theorem `normalizedCocycle` proves `NormalizedCocycleStatement.{uF, uV}` (module
`Cocycle`) for the normalized intertwining operators of p-adic `GL_N`. Composing the
operators for two successive permutations gives the operator for their product,
with the second operator evaluated on the permuted inducing data and parameters.
For rational presentations `P₁`, `Q` and `P₃` of the first, second and composite
operators, respectively, Lean states the identity after clearing denominators.
At each parameter `s`, it multiplies the composite of the two numerator maps by
`P₃.denAt s` and the numerator of `P₃` by `P₁.denAt s * Q.denAt (permutedParameter σ s)`.
This equality applies even when a denominator vanishes.

## Local coefficient inputs

- In `normalizedCocycle_of_leviPinned`, the pinned comparison of Levi-stabilized Shahidi
  local coefficients with pair gamma factors,
  `Shahidi.LeviPinnedLocalCoefficientGammaStatement` (module
  `Shahidi/LeviPinnedLocalCoefficientStatements`) at the universe `max uF uV`, implies
  `NormalizedCocycleStatement.{uF, uV}`. The universe `max uF uV` is that of the
  representation spaces of the blocks.
- In `normalizedCocycle_of_leviUniform`, the uniform comparison
  `Shahidi.LeviUniformLocalCoefficientGammaStatement` and the self-dual evaluation
  `Shahidi.LeviPinnedLocalCoefficientEvaluationStatement` (same module), both at the
  universe `max uF uV`, imply `NormalizedCocycleStatement.{uF, uV}`. The proof applies
  `normalizedCocycle_of_leviPinned` to `Shahidi.leviPinnedLocalCoefficientReduction`
  (module `Shahidi/LeviPinnedLocalCoefficientReductionProof`), which derives the pinned
  comparison from these two statements.

## Proof

The proof composes Library theorems.

1. `normalizedCocycleReduction` (module `CocycleReduction`) derives the cocycle relation
   from the following four inputs.
   - the existence of rational presentations of the unnormalized operators,
     `unnormalizedPresentationExistence_proof` (module `UnnormalizedExistenceProof`)
   - the existence of the pair factors of the normalizing factors,
     `inversionPairFactorsExistence` (module `PairFactorExistenceProof`)
   - the composition law of the convergent intertwining integrals for length-additive
     pairs of permutations, `integralCocycle` (module `CocycleIntegral`)
   - the normalized inverse relation for adjacent transpositions,
     `NormalizedAdjacentInverseStatement`.
2. Three reductions give the adjacent inverse relation.
   - `normalizedAdjacentInverseReduction` (module `CocycleAdjacentInverseReduction`)
     derives it from the gamma composition of standard two-block induction for
     irreducible admissible blocks, `TwoBlockGammaCompositionStatement`.
   - `twoBlockGammaCompositionReduction` (module
     `CocycleGammaSquareIntegrableReduction`) derives that from its case of essentially
     square-integrable blocks, `SquareIntegrableTwoBlockGammaCompositionStatement`.
   - `squareIntegrableGammaCompositionLeviReduction` (module `CocycleGammaLeviReduction`)
     derives the square-integrable case from the pinned comparison of Levi-stabilized
     local coefficients.
3. `normalizedCocycle` supplies `normalizedCocycle_of_leviUniform` with
   `Shahidi.leviUniformLocalCoefficientGamma` (module
   `Shahidi/LeviUniformLocalCoefficientGammaProof`) and
   `Shahidi.leviPinnedLocalCoefficientEvaluation` (module
   `Shahidi/LeviPinnedLocalCoefficientEvaluationProof`). The uniform comparison
   chooses measures independent of the representations at each pair of ranks.
   One evaluation per pair of ranks fixes the normalization for the self-dual
   measures. The pinned reduction then transports the comparison from characters
   of conductor zero to arbitrary nontrivial unitary additive characters.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, property (1), printed p. 607, gives the following identity for `σ, σ' ∈ S_m`,
`N(σ', σπ, σs) N(σ, π, s) = N(σ'σ, π, s)`. MW refer on p. 608 to Shahidi's results on
local coefficients and the normalization of intertwining operators. The proof here follows
that dependence by reducing the relation to the rank-one case, and the rank-one case to the
comparison of Shahidi's local coefficients with Rankin–Selberg gamma factors.
