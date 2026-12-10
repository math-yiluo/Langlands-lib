# Normalized operators of three blocks moved past each other

This module contains the three-block computation used by Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3, printed p. 623, together
with the transport lemmas it needs.

## Transport

`blockShape_heq_of_size` shows that block shapes of equal ranks whose lengths and sizes
agree are heterogeneously equal (from `BlockShape.ext_of_size`), and
`blocks_heq_of_shape_heq` that block families on such shapes are heterogeneously equal
when their blocks are. `isNormalizedHolomorphicAt_congr` states that holomorphy of
`N(σ, π, s)` is unchanged under an equality of the ranks and heterogeneous equalities of the
shapes, blocks, parameters and permutations; it is proved by substitution.

## Composition

`isNormalizedHolomorphicAt_of_eq_one`: the normalized operator of the identity permutation
is holomorphic everywhere, by the identity presentation (`exists_identity_presentation`).
`isNormalizedHolomorphicAt_mul_of_length_additive`: if the inversion counts of `σ` and `τ`
add, holomorphy of `N(σ, π, ·)` at `s` and of `N(τ, σπ, ·)` at `σs` gives holomorphy of
`N(τσ, π, ·)` at `s`. The proof composes the two regular normalized presentations with
`exists_normalized_compose_of_cocycleAt`, whose cocycle hypothesis is
`cocycleAt_of_length_additive`.

## Three blocks

`threeBlocksOf a b c` is the ordered shape `(a, b, c)` of a rank `N = a + (b + c)`. Let
`ρ = (ρ₀, ρ₁, ρ₂)` be irreducible admissible blocks on it.

- `isNormalizedHolomorphicAt_swapLastPair`: `N((1 2), ρ, w)` is holomorphic where
  `N((0 1), (ρ₁, ρ₂), (w₁, w₂))` is.
- `isNormalizedHolomorphicAt_swapFirstPair`: `N((0 1), ρ, w)` is holomorphic where
  `N((0 1), (ρ₀, ρ₁), (w₀, w₁))` is.

Each swap is block diagonal for the bracketing of the three blocks into the untouched block
and the swapped pair. `blockDiagonalHolomorphy` gives holomorphy of the block-diagonal
operator from the swapped pair and the identity operator of one block
(`isNormalizedHolomorphicAt_of_eq_one`), and `isNormalizedHolomorphicAt_congr` transports it
from the flattened bracketing to `threeBlocksOf`.

- `isNormalizedHolomorphicAt_moveLastToFront`: if `N((0 1), (ρ₀, ρ₂), ·)` is holomorphic at
  `(w₀, w₂)` and `N((0 1), (ρ₁, ρ₂), ·)` at `(w₁, w₂)`, then `N((0 1)(1 2), ρ, ·)` is
  holomorphic at `w`.
- `isNormalizedHolomorphicAt_moveFirstToBack`: if `N((0 1), (ρ₀, ρ₁), ·)` is holomorphic at
  `(w₀, w₁)` and `N((0 1), (ρ₀, ρ₂), ·)` at `(w₀, w₂)`, then `N((1 2)(0 1), ρ, ·)` is
  holomorphic at `w`.

Each is the composite of the two adjacent swaps: the first swap is applied to `ρ`, the second
to the permuted blocks on the shape `(a, c, b)` or `(b, a, c)`, transported to
`threeBlocksOf`, and the inversion counts `1 + 1 = 2` add, so
`isNormalizedHolomorphicAt_mul_of_length_additive` applies.
