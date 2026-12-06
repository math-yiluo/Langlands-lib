# The product of the archimedean Weyl representatives of `σ` and `σ⁻¹`

For a block shape `B` of `N` and a permutation `σ` of its blocks, the module `Archimedean.Basic`
defines the Weyl representative `w_σ = weylRepresentative F B σ` as the Tits lift `titsLift` of
the coordinate permutation `B.blockPermutation σ⁻¹`. The representative of `σ⁻¹` for the
permuted shape `σB` is `weylRepresentative F (permutedShape B σ) σ⁻¹`. Their product
`t = w_{σ⁻¹} w_σ` is a diagonal matrix of signs, constant on each block of `B`. The sign on
block `i` is `(-1)^{e_i}`, where `e_i` is the sum of the sizes `N_j` of the blocks `j` that `σ`
inverts with `i`, that is, `i < j` and `σ j < σ i`, or `j < i` and `σ i < σ j`. It can be the
identity: for instance when two blocks of size `2` are exchanged, `e_1 = e_2 = 2`.

## Main result

`slice_weylProduct_mul`: let `c i` be scalars with `(π i).gkRep (-1) v = c i • v` for all
`K`-finite `v` of the block `π i` (`Block.exists_centralSign` provides them for irreducible
blocks). If the slice `slice B s f g` lies in `kFiniteLeviProduct π`, then

`slice B s f (t * g) = (∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}) • slice B s f g`.

## Proof

- The coordinate computation uses only the combinatorics of the Tits lift, which is the same as
  for the p-adic `titsLift` and `titsExponent` of `Langlands.Representation.NormalizedIntertwining.Basic`.
  The coordinate permutation of
  `σ⁻¹` for `σB` is the inverse of that of `σ` for `B`. A coordinate of block `i` and one of block
  `j` are inverted by the coordinate permutation exactly when `i < j` and `σ j < σ i`. Counting
  inversions by whole blocks gives
  `titsExponent τ x + titsExponent τ⁻¹ (τ x) = e_i` for every coordinate `x` of block `i`. The
  entries of `titsLift τ⁻¹ * titsLift τ` are `(-1)^{that sum}` on the diagonal and `0` elsewhere.
  So `t = B.leviEmbedding F l`, where `l` is the element of the block Levi with
  `l_i = (-1)^{e_i}` (`weylProduct_eq_levi`).
- `|det l_i|_F = 1`, because the normalized absolute value of the determinant is a homomorphism
  to `ℝ_{>0}` and `(-1)² = 1`. So the inducing character is unchanged by `m ↦ m l`, and the slice
  at `l g` is the right translate `m ↦ (slice at g)(m l)` (`slice_levi_weylProduct`).
- For `K`-finite `v` of `π_i`, `v(x (-1)^e) = c_i^e v(x)`, by induction on `e` from
  `gkRep (-1) v = c_i • v`, since `gkRep` acts by right translation. Thus each product
  `kFiniteProduct π v` is multiplied by `∏_i c_i^{e_i}` under `m ↦ m l`. By linearity the same
  holds on the span `kFiniteLeviProduct π`.
- `∏_i c_i^{e_i} = ∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}`: the two sums in `e_i` reindex as the
  products over the inversions (`prod_blockSignExponent`).
