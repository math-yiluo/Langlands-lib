# The inducing characters along the forward and the common radicals

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointCharacters`.
Notation: `B` a block shape with blocks of sizes `n_i`, `σ` a permutation of the blocks,
`σB = permutedShape B σ` (block `j` of `σB` is block `σ⁻¹ j` of `B`), `σ m = permutedLevi B σ m`,
`d_i(m) = blockNorm B m i = ‖det m_i‖^{dim_ℝ F}`, `ρ_i = blockHalfExponent B.size i`, and
`ρ'_j = blockHalfExponent (σB).size j`. The inducing character is
`χ_s(m) = ∏_i d_i(m)^{s_i + ρ_i}` (`inducingCharacter_eq_prod`).

## Products over pairs of blocks

- `prod_pair_ratio`: a product over a set `c` of ordered pairs of the ratios
  `d_a^{n_b} / d_b^{n_a}` is `∏_a d_a^{e_a}` with
  `e_a = ∑_{b : c(a,b)} n_b − ∑_{b : c(b,a)} n_b`.
- `prod_upperPair_subtype`: a product over a subtype of upper pairs as a double product.
- `blockHalfExponent_eq_sum`, `blockHalfExponent_permuted`: `2ρ_i = ∑_{l > i} n_l − ∑_{l < i} n_l`
  and `2ρ'_{σ i} = ∑_{σ l > σ i} n_l − ∑_{σ l < σ i} n_l`.
- `forward_exponent`, `common_exponent`: for every `i`,
  `∑_{l < i, σ i < σ l} n_l − ∑_{l > i, σ l < σ i} n_l = ρ'_{σ i} − ρ_i` and
  `∑_{l > i, σ i < σ l} n_l − ∑_{l < i, σ l < σ i} n_l = ρ_i + ρ'_{σ i}`, by comparing the
  contribution of each block `l`.

## The scaling factors

- `coe_forwardScale`: `forwardScale B σ m = ∏_i d_i(m)^{ρ'_{σ i} − ρ_i}`. `forwardScale` (module
  `WeylCovariantExchange`) is the product of `orderedBlockScale` over the pairs of blocks of `σB`
  that `σ⁻¹` inverts, the factor by which conjugation by `m` scales Haar measure on `N_σ`.
- `coe_commonRadicalModulus`: `commonRadicalModulus B σ m = ∏_i d_i(m)^{ρ_i + ρ'_{σ i}}`.

## The character identities

- `inducingCharacter_permutedLevi`: `χ^{σB}_{σ s₀}(σ m) = ∏_i d_i(m)^{s₀ i + ρ'_{σ i}}`.
- `inducingCharacter_permutedLevi_eq`: `χ^{σB}_{σ s}(σ m) = forwardScale(m) · χ_s(m)`.
- `conj_inducingCharacter_mul`: `conj χ^{σB}_{σ(−s̄)}(σ m) · χ_s(m) = commonRadicalModulus(m)`: the
  parameters cancel and the half-sums add.
- `forwardScale_reverse_mul`: `forwardScale_{σB, σ⁻¹}(σ m) · χ^{σB}_{σ s₀}(σ m) = χ_{s₀}(m)`, the
  first identity for `(σB, σ⁻¹)` transported along `σ⁻¹(σB) = B`
  (`inducingCharacter_eq_of_shape_eq` with the Library's `permutedShape_reverse`, `reverseLevi`).
- `reverseWeyl_conj_permutedLevi`: `w_{σ⁻¹} ι_{σB}(σ m) w_{σ⁻¹}⁻¹ = ι_B(m)`
  (`leviEmbedding_eq_of_shape_eq`).

## Mathematical content

These are the exponent computations used by the Library's proof of the unnormalized adjoint
identity from the bridge (module `UnnormalizedAdjointReductionProof`). With the normalization
`I(π, s) = Ind(π ⊗ |det|^s δ_P^{1/2})`, the modulus of `M` on `N_σ` turns `δ_P^{1/2}` into
`δ_{P'}^{1/2}`, and the complex conjugate of the character of `g ∈ I(σπ, −σs̄)` at `σm`,
multiplied by the character of `f ∈ I(π, s)` at `m`, is the modulus of the common radical
`U_B ∩ w⁻¹ U_{σB} w` (`conj_inducingCharacter_mul`); without the conjugation an exponent
`s_i − s̄_i` would remain. These computations belong to the Lean development; the adjoint
property itself, for the normalized operators, is stated without proof in
Mœglin–Waldspurger 1989, §I.1 (4), printed pp. 607–608.
