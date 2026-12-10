# Splitting one block of a pair into two

This module proves the induction-in-stages step of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3, printed p. 623. Let `(π₀, π₁)` be two
irreducible admissible blocks and embed `π₀` into `I((ρ₀, ρ₁), (x₀, x₁))`. Inducing in stages
embeds `I((π₀, π₁), t)` into `I((ρ₀, ρ₁, π₁), (t₀ + x₀, t₀ + x₁, t₁))`, and the operator
exchanging the two blocks of the pair is the restriction of the operator moving `π₁` in front
of `ρ₀` and `ρ₁`. When the normalizing factors agree, holomorphy of the two pair operators for
`(ρ₀, π₁)` and `(ρ₁, π₁)` gives holomorphy of the operator for `(π₀, π₁)`. The same holds for
an embedding of the second block.

## Stage maps

- `flattenedParameter w` is the parameter of a flattened shape whose value at the inner block
  `j` of `i` is `w i j`.
- `orderedRefinementTensorFactors_flattened`: the factors of the inner inductions of the
  flattened twisted blocks are the twisted inner blocks.
- `oneBlockZeroTwistInducedEquiv`: a representation `X` of `GL_c` is equivalent to the
  normalized induction of `X[0]` from the one-block shape. It lets an untouched block be
  treated as an inner induction.
- `innerInducedMapCast` transports an injective map into an induction of twisted blocks along
  equalities of the shape, the blocks and the parameter. `InnerStageMaps` and
  `flattenedStageMaps` turn injective block maps into the inner inductions into fixed stage
  maps of the flattened blocks, the input of
  `normalizedHolomorphicAt_of_fixedRefinementStageMaps`.

## Normalizing factors of one and two inversions

`normalizingNumerator_of_inversions_eq_singleton`, `normalizingDenominator_of_inversions_eq_singleton`,
`normalizingNumerator_of_inversions_eq_pair` and `normalizingDenominator_of_inversions_eq_pair`
evaluate the products over inversions defining `r(σ, π, s)` when `σ` has exactly one, or
exactly two, inversions.

`IsPairFactorSplitting A₀ B₀ A₁ B₁ A₂ B₂ y₁ y₂` states that the pair factors of `(A₀, B₀)`
split as those of `(A₁, B₁)` at `z + y₁` times those of `(A₂, B₂)` at `z + y₂`: for all
choices of the `L`-polynomials `P, P₁, P₂` and `ε`-monomials of the three pairs there is `c`
such that for `Re z > c` the numerator `P(q^{-(1+z)})` does not vanish,
`P₁(q^{-(1+z+y₁)}) P₂(q^{-(1+z+y₂)}) = P(q^{-(1+z)})`, and the same identity holds for
`P(q^{-z}) ε(z)`. In the uses, `B₀ = π₁^∨` is the contragredient of the second block.

## Splitting the first block

On the shape `(a + b, c)`, `firstSplitBlocks` and `firstSplitParameter` give the bracketing
`(ab)c`: inner blocks `(ρ₀, ρ₁)` with parameter `x` and `π₁` with parameter `0`.

- `permutationInversions_pairPastLast`: the inversions of `(0 1)(1 2)` on three blocks are
  `(0, 2)` and `(1, 2)`; `permutationInversions_swap_zero_one'`: the only inversion of `(0 1)`
  on two blocks is `(0, 1)`.
- `firstSplit_chamber`: `u t = (t₀ + x₀, t₀ + x₁, t₁)` maps a convergence chamber of `(0 1)`
  into every given convergence chamber of `(0 1)(1 2)`.
- `firstSplit_factors`: when the pair factors split (`IsPairFactorSplitting` for
  `(π₀, π₁^∨)`, `(ρ₀, π₁^∨)`, `(ρ₁, π₁^∨)` with shifts `x₀`, `x₁`), the normalizing factors of
  `((0 1), π, t)` and of `((0 1)(1 2), (ρ₀, ρ₁, π₁), u t)` agree, with nonzero numerator, on a
  convergence chamber. The two inversions `(0, 2)` and `(1, 2)` contribute the factors of
  `(ρ₀, π₁^∨)` and `(ρ₁, π₁^∨)` at `t₀ - t₁ + x₀` and `t₀ - t₁ + x₁`.
- `firstSplit_refinedHolomorphy`: `N((0 1)(1 2), (ρ₀, ρ₁, π₁), ·)` is holomorphic at
  `(s₀ + x₀, s₀ + x₁, s₁)` when `N((0 1), (ρ₀, π₁), ·)` is holomorphic at `(s₀ + x₀, s₁)` and
  `N((0 1), (ρ₁, π₁), ·)` at `(s₀ + x₁, s₁)`, by `isNormalizedHolomorphicAt_moveLastToFront`.
- `FirstSplitStageMap` and `firstSplitStageMaps`: the injective block maps
  `π₀ → I((ρ₀, ρ₁), x)` and `π₁ ≅ I(π₁[0])` into the inner inductions.

`isNormalizedHolomorphicAt_of_firstBlockEmbedding`: let `π₀` embed into `I((ρ₀, ρ₁), x)`, the
blocks of `π` and `ρ` being irreducible and admissible. If the pair factors of `(π₀, π₁^∨)`
split as those of `(ρ₀, π₁^∨)` and `(ρ₁, π₁^∨)` shifted by `x₀` and `x₁`, and
`N((0 1), J₁, ·)` is holomorphic at `(s₀ + x₀, s₁)` and `N((0 1), J₂, ·)` at
`(s₀ + x₁, s₁)` for `J₁ = (ρ₀, π₁)` and `J₂ = (ρ₁, π₁)`, then `N((0 1), π, ·)` is holomorphic
at `s`. The proof applies `normalizedHolomorphicAt_of_fixedRefinementStageMaps` to the stage
maps, the chamber lemma, the factor lemma and the refined holomorphy.

## Splitting the second block

On the shape `(a, b + c)`, `secondSplitBlocks` and `secondSplitParameter` give the bracketing
`a(bc)`: inner blocks `π₀` with parameter `0` and `(ρ₀, ρ₁)` with parameter `x`.
`permutationInversions_firstPastPair` (the inversions of `(1 2)(0 1)` are `(0, 1)` and
`(0, 2)`), `secondSplit_chamber`, `secondSplit_factors`, `secondSplit_refinedHolomorphy`
(through `isNormalizedHolomorphicAt_moveFirstToBack`), `SecondSplitStageMap` and
`secondSplitStageMaps` are the counterparts of the lemmas above, with
`u t = (t₀, t₁ + x₀, t₁ + x₁)`.

`isNormalizedHolomorphicAt_of_secondBlockEmbedding`: let `π₁` embed into `I((ρ₀, ρ₁), x)`. If
the pair factors of `(π₀, π₁^∨)` split as those of `(π₀, ρ₀^∨)` and `(π₀, ρ₁^∨)` shifted by
`-x₀` and `-x₁`, and `N((0 1), (π₀, ρ₀), ·)` is holomorphic at `(s₀, s₁ + x₀)` and
`N((0 1), (π₀, ρ₁), ·)` at `(s₀, s₁ + x₁)`, then `N((0 1), π, ·)` is holomorphic at `s`.
