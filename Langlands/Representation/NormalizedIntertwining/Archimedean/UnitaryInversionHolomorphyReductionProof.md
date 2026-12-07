# Proof of the reduction of archimedean unitary holomorphy to adjacent transpositions

The module proves `UnitaryInversionHolomorphyReductionStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyReduction`):
for `GL_N(ℝ)` and `GL_N(ℂ)`, the cocycle relation of the normalized operators
(`NormalizedCocycleStatement`), the existence of presentations of the unnormalized operators
(`UnnormalizedPresentationExistence`), and holomorphy for adjacent transpositions of
unitarizable blocks on the unitary axis (`AdjacentUnitaryHolomorphyStatement`) imply the
first assertion of Mœglin–Waldspurger (1989), §I.1 (3), for every permutation
(`UnitaryInversionHolomorphyStatement`).

## Results

- `unitaryInversionHolomorphy_of_adjacent`: for archimedean data `S` of a field `F`,
  `UnitaryInversionHolomorphyFor F S` follows from `NormalizedCocycleFor F S`, entire
  `ε`-factors, block parameters of irreducible admissible blocks, normalized presentations
  for every permutation and every `ψ_a`, and `AdjacentUnitaryHolomorphyFor F S`.
- `unitaryInversionHolomorphyReduction : UnitaryInversionHolomorphyReductionStatement`.

## Proof

The generic result is proved by strong induction on the number of inversions of `σ`, for all
block shapes of size `N` at once, as in the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedAdjacentReduction`.

- If `σ = 1`, the blocks have parameters `ds`, and `normalizedHolomorphicAt_one` gives
  holomorphy of the identity presentation.
- If `σ ≠ 1`, it has an adjacent descent: indices `i`, `j = i + 1` with `σ(j) < σ(i)`
  (`PositiveSpherical.exists_descent`). Let `τ` be the transposition `(i j)`. Then `(i, j)`
  is an inversion of `σ`, so `Re(s_i - s_j) = 0` and `AdjacentUnitaryHolomorphyFor F S`
  gives holomorphy of `N(τ, π, ·)` at `s`. The permutation `στ` has one inversion fewer
  (`permutationInversionCount_mul_simpleReflection`), so `σ = (στ)τ` is length-additive, and
  by `permutationInversions_mul_of_length_additive` every inversion `(a, b)` of `στ` gives
  the inversion `(τ⁻¹ a, τ⁻¹ b)` of `σ`. Hence the permuted parameter `τ s` satisfies the
  hypothesis for `στ` and the permuted blocks `τ π`, which are again irreducible admissible
  and unitarizable, and the induction hypothesis gives holomorphy of `N(στ, τπ, ·)` at
  `τ s`.
- The composition result `normalizedHolomorphicAt_mul` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition`), with
  the cocycle relation and a normalized presentation of `σ`, gives holomorphy of
  `N((στ)τ, π, ·) = N(σ, π, ·)` at `s`.

For `F = ℝ` and `F = ℂ` the inputs of the generic result are: the two components of the
cocycle relation and of adjacent holomorphy; `realPairEpsilon_differentiable` and
`complexPairEpsilon_differentiable`; `exists_realBlockParameters` and
`exists_complexBlockParameters` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockParameterExistence`); and
`exists_realNormalizedPresentation` and `exists_complexNormalizedPresentation` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence`),
applied to the two components of `UnnormalizedPresentationExistence`.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989), §I.1, printed pp. 607–608. On p. 608, in the proof of (2), MW decompose
`N(σ, π, ·)` by the cocycle relation (1) into operators of elementary symmetries, each
exchanging two adjacent blocks, and deduce regularity of the product from regularity of the
factors. The induction above is this argument, with one adjacent transposition split off
at a time.
