# Weyl representatives and inversion coordinates in length-additive products over `ℝ` and `ℂ`

The theorems of `CocycleHaar` and `ExchangeIdentity` give the group-theoretic facts
needed to compose two archimedean intertwining integrals. The construction works over an `RCLike` field `F`, i.e. over `ℝ` and
`ℂ`, and uses block permutations `σ, τ` of a block shape `B` with
`ℓ(τσ) = ℓ(τ) + ℓ(σ)`. Here `ℓ` is `permutationInversionCount`.

## Results

- `titsLift_mul_of_length_additive`: for permutations `x, y` of `Fin n` with
  `ℓ(xy) = ℓ(x) + ℓ(y)`, `titsLift F (x * y) = titsLift F x * titsLift F y`.
- `weylRepresentative_mul_of_length_additive`: if the block lengths add, then
  `weylRepresentative F B (τ * σ) = weylRepresentative F (permutedShape B σ) τ *
  weylRepresentative F B σ`.
- `continuous_inversionRadical`: the coordinate map `x ↦ n_σ(x)` of the
  inversion radical `N_σ` (`inversionRadical F B σ`) is continuous.
- `exists_inversionProduct`: let `μ` be σ-finite, left-invariant and
  negation-invariant on `F`, for instance an additive Haar measure. If the block
  lengths add, there is a map `c` from pairs of inversion coordinates of `σ`
  (for `B`) and of `τ` (for `permutedShape B σ`) to inversion coordinates of
  `τσ`. It carries the product of the coordinate measures `μ^{⊗}` to the
  coordinate measure, and
  `n_{τσ}(c(x, y)) = w_τ n_σ(x) w_τ⁻¹ n_τ(y)`.
- `titsSign_inv'`: the sign matrix of a permutation is its own inverse.

## Proofs

The Tits lift is `titsLift F w = permutation w * titsSign F w`. The sign matrix
is diagonal with entries `(-1)^{e_w(i)}`, where
`e_w(i) = #{j | i < j, w j < w i}` (`titsExponent`). In a length-additive
product the inversion set of `xy` is the disjoint union of the inversion set
of `y` and the `y`-transport of that of `x`. This is
`permutationInversions_mul_of_length_additive` in
`Langlands.Group.GL.PermutationInversionComposition`. Counting the inversions
that start at `i` gives `e_{xy}(i) = e_x(y i) + e_y(i)`. Comparing matrix
entries of `permutation (xy) * titsSign (xy)` and
`permutation x * titsSign x * permutation y * titsSign y` then proves
`titsLift_mul_of_length_additive`.

The block version follows from `coordinatePerm_mul` and
`coordinatePerm_length_additive` (`Langlands.Representation.NormalizedIntertwining.CocycleWeyl`).
They say that the coordinate permutation of `τσ` is the product of the
coordinate permutations, and that its length is additive when the block
lengths are.

In `CocycleHaar`, a private equivalence matches the block inversion
coordinates `InversionCoordinates B σ` (pairs of an inverted block pair and a
matrix position in that block) with the root coordinates
`InversionRoot (coordinatePerm B σ)` of
`Langlands.Group.GL.InversionUnipotentHaar`. Under this equivalence
`inversionRadical F B σ` is the inverse of the homeomorphism
`inversionCoordinates`. The lemma `continuous_inversionRadical` in `ExchangeIdentity` uses the coordinate homeomorphism to give continuity.

`exists_inversionProduct` composes four coordinate changes:

1. the equivalences above for `σ` and `τ`, which preserve product measures
   (`measurePreserving_piCongrLeft`);
2. a sign change `x_r ↦ (-1)^{e_w(i)+e_w(j)} x_r` on the root coordinates of
   `σ`, with `w` the coordinate permutation of `τ`. It realizes conjugation by
   the sign matrix of `w`, and it preserves `μ^{⊗}` because `μ` is
   negation-invariant;
3. the measure-preserving product map `inversionProduct` of
   `Langlands.Group.GL.InversionUnipotentHaar`
   (`inversionProduct_measurePreserving`), which sends `(u, v)` to
   `p_w u p_w⁻¹ v`, with `p_w` the permutation matrix;
4. the equivalence for `τσ`.

The identity for `n_{τσ}(c(x, y))` follows from `inversionProduct_val`, the
conjugation formula for the sign change, and
`w_τ = permutation w * titsSign w`.
