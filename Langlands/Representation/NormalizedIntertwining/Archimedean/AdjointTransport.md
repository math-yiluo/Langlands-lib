# Transport along `σ⁻¹(σB) = B` and the conjugated normalizing factors

This module prepares the proof of `AdjointReductionStatement` (module `AdjointReductionProof`).
For a block shape `B` of `N`, blocks `π` of `B` and `σ` a permutation of the blocks, the
operator `N(σ⁻¹, σπ, ·)` maps into the induced representation of the blocks
`σ⁻¹(σπ) = permutedBlocks σ⁻¹ (permutedBlocks σ π)` of the shape
`σ⁻¹(σB) = permutedShape (permutedShape B σ) σ⁻¹`. That shape is equal to `B`, but only
propositionally, so its block Levi, blocks and parameters are not literally those of `B`. The
module compares the slices for the two shapes. It also computes the normalizing factors of
`σ⁻¹` at the parameter `−σt̄` from those of `σ` at `t`, assuming the conjugation of the pair
factors `UnitaryPairFactorConjugationFor` (module `AdjointInputs`).

## Definitions

- `reverseLevi B σ : B.Levi F → (σ⁻¹(σB)).Levi F` reads an element `m` of the block Levi of
  `B` as an element of the block Levi of `σ⁻¹(σB)`: block `i` of the latter is block
  `σ⁻¹(σ i) = i` of `B`.
- `reverseChart B σ`, the linear map from compact charts of `σ⁻¹(σB)` to compact charts of
  `B` given by `χ ↦ (k, m) ↦ χ k (reverseLevi B σ m)` (`reverseChart_apply`).
- `reverseParameter t = permutedParameter σ (fun i => −conj (t i))`, the parameter `−σt̄` of
  `I(σπ, ·)` paired with `I(π, t)` in the adjoint identity.

## Main results

- `slice_eq_of_shape_eq` and `comp_mem_kFiniteLeviProduct_of_shape_eq`: for equal shapes
  `C = B`, a map `e` of block Levis with `e m` heterogeneously equal to `m`, and heterogeneously
  equal parameters (respectively blocks), slices agree under `e`, and `e` carries
  `kFiniteLeviProduct` of the blocks of `C` into that of the blocks of `B`.
- `σ⁻¹(σB) = B` is `permutedShape_reverse` of the module `NormalizedIntertwining.WeylRepresentativeGeometry`. `reverseLevi_heq`, `permutedBlocks_reverse_heq` and
  `permutedParameter_reverse_heq`: `reverseLevi B σ m`, `σ⁻¹(σπ)` and `σ⁻¹(σy)` are
  heterogeneously equal to `m`, `π` and `y`.
- `slice_eq_reverseChart`: for `u ∈ I(σ⁻¹(σπ), σ⁻¹(σy))` `K`-finite and `k ∈ K`,
  `slice B y u k = reverseChart B σ (compactRestriction u) k`.
- `reverseChart_mem_kFiniteLeviProduct`: for `u` a `K`-finite vector of `I(σ⁻¹(σπ), y)`,
  `reverseChart B σ (compactRestriction u) k ∈ kFiniteLeviProduct π`.
- `prod_permutationInversions_inv`: for a permutation `τ` of `Fin m` and `G` with values in a
  commutative monoid, `∏_{(k,l) ∈ inv(τ⁻¹)} G(k,l) = ∏_{(i,j) ∈ inv(τ)} G(τ j, τ i)`;
  `prod_permutationInversions_reverse` is the same identity for `σ⁻¹` on the shape `σB`.
  Here `inv(τ) = permutationInversions m τ = {(i, j) | i < j, τ j < τ i}`.
- `reverseParameter_sub`: `(−σt̄)(σ j) − (−σt̄)(σ i) = conj(t i − t j)`.
- `reverseParameter_cone`: if `c < Re(t i − t j)` for all `(i, j) ∈ inv(σ)`, then
  `c < Re((−σt̄)(k) − (−σt̄)(l))` for all `(k, l) ∈ inv(σ⁻¹)`. So the cone of `σ` at `t` is
  carried into the cone of `σ⁻¹` at `−σt̄`.
- `normalizingFactors_reverse_conj`: assume `UnitaryPairFactorConjugationFor F S`. Let the blocks
  `π i` be irreducible admissible and unitarizable for `S`, let `−1 ∈ K` act on the `K`-finite
  vectors of `π i` by the scalar `c i`, and let `ds` and `ds'` be block parameters of `π` and
  of `σπ` (`IsBlockParameters`). Then for every `t`
  - `conj(normalizingNumerator S σ⁻¹ ds' (−σt̄)) = normalizingNumerator S σ ds t`, and
  - `conj(normalizingDenominator S σ⁻¹ ds' a (−σt̄)) =
    (∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}) · normalizingDenominator S σ ds a t`,

  where `N_i = B.size i`.

## Proof

The transport lemmas use `subst` on the equality of shapes, after which heterogeneous equality
becomes equality. `prod_permutationInversions_inv` reindexes the product along the bijection
`(i, j) ↦ (τ j, τ i)` from `inv(τ)` onto `inv(τ⁻¹)`.

For `normalizingFactors_reverse_conj`, block `σ i` of `σπ` is block `σ⁻¹(σ i) = i` of `π`, so
`ds'(σ i)` is a second parameter of `π i`. Apply `UnitaryPairFactorConjugationFor` to the
blocks `π i`, `π j` with the parameters `ds i`, `ds'(σ i)`, `ds j`, `ds'(σ j)`. Rewrite both
products over `inv(σ⁻¹)` as products over `inv(σ)` by `prod_permutationInversions_reverse`. The
factor of `σ⁻¹` at the inversion `(σ j, σ i)` is evaluated at
`(−σt̄)(σ j) − (−σt̄)(σ i) = conj(t i − t j)` (`reverseParameter_sub`), and the conjugation
identities turn it into the factor of `σ` at `(i, j)`. For the numerator this is the
`L`-factor identity at `1 + t i − t j`. For the denominator it is the `L`-factor identity at
`t i − t j` times the `ε`-factor identity, which contributes the sign `c_i^{N_j} c_j^{N_i}`.
