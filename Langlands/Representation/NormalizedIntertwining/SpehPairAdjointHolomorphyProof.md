# Adjoint transfer of holomorphy for two Speh blocks

This module proves `SpehPairAdjointHolomorphyStatement` as the theorem
`spehPairAdjointHolomorphy`. The statement is in
`SpehPairDominationInputs`. It is a holomorphy implication for two p-adic
Speh blocks. It results from the compact Hermitian form of the duality in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (4) (printed
p. 607). The Library proves that form as `adjoint`. It keeps the original
blocks, where MW's version uses their smooth contragredients; the
statement's Markdown explains the difference.

The setting is as follows. δ and δ′ are irreducible, unitarizable,
square-integrable representations of GL_n(F) and GL_{n′}(F). J = (J₀, J₁)
is a pair of blocks where J₀ is a Speh block for (δ, k) and J₁ is a Speh
block for (δ′, k′). J′ = (J₁, J₀) is the swapped pair, and σ is the
transposition (0 1). The statement says: if N(σ, J′, ·) is holomorphic at
(−c̄′, −c̄), then N(σ, J, ·) is holomorphic at s = (c, c′).

## Proof

The proof applies `adjacentSwap_normalizedHolomorphicAt_of_adjoint` from
`AdjacentAdjointHolomorphy` to the blocks J and the adjacent indices 0
and 1. It checks that theorem's hypotheses as follows.

1. Irreducibility. The hypothesis provides a normalized presentation of
   N(σ, J′, ·), and that presentation carries pair factors for each
   inversion of σ. For the inversion (0, 1), the factor includes a
   block-pair L-polynomial for J′₀ and the contragredient of J′₁. By
   `IsBlockPairLPolynomial.isIrreducible`, J′₀ = J₁ and the contragredient
   of J′₁ = J₀ are irreducible. J₀ is admissible, so
   `SmoothRep.isIrreducible_contragredient_iff` makes J₀ irreducible.
2. Admissibility. `IsSpehBlock.isAdmissible` shows that J₀ and J₁ are
   admissible, since δ and δ′ are admissible as square-integrable
   representations.
3. Invariant positive forms. `IsSpehBlock.isUnitarizable` makes the
   irreducible Speh blocks J₀ and J₁ unitarizable. A chosen invariant
   positive definite Hermitian form on each serves as the forms h.
4. The hypothesis of the adjacent theorem. That theorem needs holomorphy
   of N(σ, σJ, ·) at `permutedParameter σ (fun i => -star (s i))`. The
   permuted shape `permutedShape (twoBlocks m m′) σ` is heterogeneously
   equal to `twoBlocks m′ m` (`twoBlocks_heq_permutedShape`, with total
   ranks equal by commutativity of addition). Under this identification
   σJ is J′ blockwise, by J′₀ = J₁ and J′₁ = J₀. For s = (c, c′) the
   permuted parameter is (−c̄′, −c̄) by computation. So `isNormalizedHolomorphicAt_of_heq`
   turns the hypothesis into the required holomorphy.

The conclusion of the adjacent theorem is holomorphy of N(σ, J, ·) at s,
which is the claim.
