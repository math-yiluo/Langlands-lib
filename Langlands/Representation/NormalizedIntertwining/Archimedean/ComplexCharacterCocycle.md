# The normalized cocycle on complex character blocks

## Results

- `complexNormalizedCocycleAt_of_lengthAdditive hπ a hlen`: let `π` be irreducible admissible
  blocks of `GL(ℂ)` of any block shape, and let `σ, τ` be permutations with
  `ℓ(τσ) = ℓ(τ) + ℓ(σ)` (`permutationInversionCount`). Then
  `NormalizedCocycleAt complexParameterSystem a σ τ π` holds: normalized presentations of
  `N(σ, π, ·)`, `N(τ, σπ, ·)` and `N(τσ, π, ·)` satisfy the cleared composition identity at
  every `s`.
- `ComplexSingletonNormalizedCocycleStatement` is a proposition. It says that for every
  `a ∈ ℂˣ`, every `n` and every tuple `π` of irreducible admissible blocks of `GL_1(ℂ)` (any
  continuous characters of `ℂˣ`), `NormalizedCocycleAt complexParameterSystem a σ τ π` holds
  for all `σ, τ ∈ S_n`. `complexSingletonNormalizedCocycle` proves it.

## Proofs

`complexNormalizedCocycleAt_of_lengthAdditive` is the complex counterpart of the Library
theorem `realNormalizedCocycleAt_of_lengthAdditive` (module
`Archimedean/RealSingletonNormalizedCocycle`) and has the same proof:

1. Take the open dense set where the denominators of `P`, `Q(σ·)` and `R` and the normalizing
   numerator of `τσ` are nonzero.
2. There the composite `T = P.compPermuted Q` is a normalized presentation of `N(τσ, π, ·)`
   (`isNormalizedPresentation_compPermuted_of_lengthAdditive`). Here `Q` presents
   `N(τ, σπ, ·)` on the permuted blocks `σπ`, and the composite evaluates `Q` at the permuted
   parameter `σs`. The Library theorem combines the length-additive composition of the standard
   intertwining integrals with the composition law for the normalizing factors. That law holds
   because, when `ℓ(τσ) = ℓ(τ) + ℓ(σ)`, the inversion set of `τσ` is the disjoint union of the
   inversions of `σ` and the inversions of `τ` pulled back along `σ`. On ordered pairs, the
   pullback is `(k, l) ↦ (σ⁻¹ k, σ⁻¹ l)`.
3. Two regular normalized values agree where the numerator is nonzero
   (`normalizedValue_eq_of_normalizingNumerator_ne_zero`). The Langlands parameters of complex
   blocks are unique up to order (`complexLanglandsParameter_perm`), and the complex pair `L`-
   and `ε`-factors do not depend on the order (`complexPairLFactor_perm`,
   `complexPairEpsilon_perm`).
4. `clearedComposition_of_values_on_open` extends the identity of values on a nonempty open
   set to the cleared identity everywhere.

`complexSingletonNormalizedCocycle` applies the Library induction on the length of `σ`,
`discreteSeriesNormalizedCocycle_of_adjacentInverse` (module
`Archimedean/DiscreteSeriesPointCocycle`). It uses the auxiliary parameter system
`characterSystem`: `complexParameterSystem` with every character declared discrete. Its
discrete-series blocks are exactly the irreducible admissible blocks of `GL_1(ℂ)`. Its
normalized presentations and normalized cocycle are those of `complexParameterSystem`,
because these do not involve the discreteness predicate. The induction needs three inputs:

- existence of normalized presentations, from `exists_complexNormalizedPresentation` and the
  Library theorem `unnormalizedPresentationExistence`;
- the length-additive case, from `complexNormalizedCocycleAt_of_lengthAdditive`;
- inversion of adjacent swaps, from `ComplexAdjacent.complexCharacterAdjacentInverse_singletons`
  (module `Archimedean/ComplexCharacterAdjacentInverse`). The block shape is the singleton
  shape because every Langlands parameter has length one.

## Sources

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, property (1), printed p. 607. J. Arthur, *Intertwining operators and residues I.
Weighted characters*, J. Funct. Anal. 84 (1989), Theorem 2.1, (R2), printed p. 28. The
reduction of the cocycle to the length-additive case and adjacent inversion is the standard
argument by reduced words; the Lean proof uses the Library form of it cited above.
