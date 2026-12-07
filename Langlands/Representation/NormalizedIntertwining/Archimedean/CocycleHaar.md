# Archimedean Weyl representatives and product measure in inversion coordinates

The Library's standard intertwining integral `IsIntertwiningIntegral` (module `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`) integrates over the radical `inversionRadical F B σ` attached to a block permutation `σ`, in its inversion coordinates, at the signed evaluation point `w_σ⁻¹ n_σ(x) g`. This module works with that radical. For a length-additive composition, these radicals multiply after conjugating the first by the second Weyl representative. The module gives this product in the archimedean block coordinates, where it preserves the product of the additive Haar measures.

Throughout, `F` is an `RCLike` field, `B` is a block shape of `N`, `weylRepresentative F B σ` is the signed Tits representative of the block permutation `σ`, `inversionRadical F B σ` is the unipotent matrix in the inversion coordinates of `σ`, and lengths are `permutationInversionCount`.

## Statements

- `weylRepresentative_mul_of_length_additive F B h`: if `ℓ(τσ) = ℓ(τ) + ℓ(σ)`, then
  `weylRepresentative F B (τσ) = weylRepresentative F (permutedShape B σ) τ * weylRepresentative F B σ`.
- `weylRepresentative_simpleReflection_mul F B hk`: for block indices with `k' = k + 1` and
  `r = simpleReflection k k'`, the product
  `weylRepresentative F (permutedShape B r) r * weylRepresentative F B r` is the diagonal matrix
  with entry `(-1)^{size k'}` at each coordinate of block `k`, `(-1)^{size k}` at each
  coordinate of block `k'`, and `1` at every other coordinate.
- `exists_inversionProduct B h μ`: let `F` carry its Borel σ-algebra and let `μ` be a σ-finite
  measure on `F` invariant under translations and under negation. If `ℓ(τσ) = ℓ(τ) + ℓ(σ)`,
  there is a map `c` from the product of the inversion coordinates of `σ` (for `B`) and of `τ`
  (for `permutedShape B σ`) to the inversion coordinates of `τσ` (for `B`), measure preserving
  from the product of the two product measures of `μ` to the product measure of `μ`, with

  `inversionRadical F B (τσ) (c X) = w_τ · inversionRadical F B σ X₁ · w_τ⁻¹ · inversionRadical F (permutedShape B σ) τ X₂`,

  where `w_τ = weylRepresentative F (permutedShape B σ) τ`.

## Proof

The Tits representative is the permutation matrix with one sign at each column. The sign exponent counts the inversions with that column as first entry. The disjoint union of inversion sets adds the sign exponents at the two transported columns. The length-additivity theorem for the ambient coordinate permutations (`coordinatePerm_length_additive`, module `Langlands.Representation.NormalizedIntertwining.CocycleWeyl`) then gives multiplicativity of the block representatives.

For an adjacent swap, only the coordinates of the first of the two blocks give a nonzero sign exponent. Each such exponent is the size of the second block, by counting the coordinates with that block index. After the swap, the roles of the blocks are reversed. The underlying coordinate permutations cancel in the product of the two representatives. The transported signs give the scalar `(-1)` to the power of the other block's size on each swapped block, and give the identity on the other coordinates.

The coordinate of a position in an inverted block is identified with the corresponding ambient inversion root. Conjugation by the diagonal sign matrix changes each of these coordinates by a factor of `±1`, and the measure is invariant under negation, so this change of signs preserves the product measure. After reindexing and changing these signs, `inversionProduct_measurePreserving` (module `Langlands.Group.GL.InversionUnipotentHaar`) applies to the product with the unsigned permutation representative. The identification of the root coordinates with block matrix entries then gives the product identity for `inversionRadical`.

## Reference

Background: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de l’École Normale Supérieure 22 (1989), 605–674, §I.1, p. 607 ([article](https://www.numdam.org/articles/10.24033/asens.1595/)), define the block-permuting intertwining operator and its inversions, which the Library predicate `IsIntertwiningIntegral` formalizes. The product identity and the measure statement of this module are derived here and are not taken from that source.
