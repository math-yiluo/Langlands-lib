# Conjugates of central fundamental elements into a two-block covered Levi

Module `Langlands.Covering.KazhdanPatterson.CoverTwoBlockJacquetValues`.

Let `σ` be a central two-cocycle on `GL_{s+1}(F)` with values in the `n`-th roots of unity, over a nonarchimedean local field `F`, and let `ϖ ∈ Fˣ`. For a simple root `b : Fin s`, write `M̃_J = kpStandardLevi σ (univ.erase b)` for the covered Levi of the maximal standard parabolic of `b`, whose shape `maximalShape b` has the two blocks `{0, …, b}` and `{b + 1, …, s}`. Write `z_b = kpFundamentalCentral σ ϖ b` for the central element of `M̃_J` lying over `diag(ϖ ^ n I_{b+1}, I_{s-b})`. Fix a second simple root `a` and the two-block covered Levi `M̃_I`, `I = univ.erase a`.

The module computes the possible projections of the conjugates `g⁻¹ z_b g` into `M̃_I`. For a representation of `M̃_I` with central character `ω` whose twist by a real block determinant character `χ_α` has a unitary central character, it computes the absolute values `|ω(g⁻¹ z_b g)|`. The geometric lemma identifies pieces of the Jacquet modules of an induced representation `i(ρ)` with conjugates of `ρ`. On such a piece, `z_b` acts by the complex scalar `ω(g⁻¹ z_b g)` (`conjugate_piece_action` in `CoverTwoBlockStrictConstituent`). The module determines only the absolute value of this scalar, which may have a nontrivial unitary factor. For instance, take the degree-one cover of `GL₂(ℚ₃)`, `ϖ = 3`, and the character `ρ(diag(x, y)) = (−1)^{v₃(x)} |x|^{−1/2} |y|^{1/2}` of the diagonal torus. Its twist by the exponents `(1/2, −1/2)` is unitary. On the piece of the identity coset, `z_0` acts by `ρ(diag(3, 1)) = −√3`, of absolute value `√3`. The case analysis of the conjugates, and hence the computation of these absolute values, assumes `ϖ ^ n ≠ 1`.

## Declarations

- `diagonal_eq_of_commute_leviSubgroup`: a diagonal matrix that commutes with the block Levi subgroup of a shape has equal entries at two coordinates of the same block.
- `card_filter_val_le` and `size_maximalShape`: the blocks of `maximalShape a` have sizes `a + 1` and `s - a`.
- `fundamentalDiagonal ϖ b k` is `ϖ ^ n` for `k ≤ b` and `1` otherwise. `coe_projection_kpFundamentalCentral` states that `z_b` projects to the diagonal matrix with these entries.
- `conj_kpFundamentalCentral_commute`, `conj_kpFundamentalCentral_mem` and `conj_kpFundamentalCentral_mem_center`: suppose `g` conjugates `M̃_J` onto `M̃_I`, that is, `x ∈ M̃_J ↔ g⁻¹ x g ∈ M̃_I`. Then `g⁻¹ z_b g` lies in `M̃_I` and is central there.
- `coe_projection_conj_kpFundamentalCentral`: if `g` projects to the permutation matrix of `w`, then `g⁻¹ z_b g` projects to the diagonal matrix with entries `fundamentalDiagonal ϖ b (w k)`.
- `fundamentalDiagonal_conj_cases`, **the two possible conjugates**: let `ϖ ^ n ≠ 1`, and let `g` project to a permutation matrix and conjugate `M̃_J` onto `M̃_I`. Then one of two cases holds:
  - `b = a`, and the diagonal of `g⁻¹ z_b g` is that of `z_a`;
  - `b + 1 = s - a`, and the diagonal is `1` on the first block of `I` and `ϖ ^ n` on the second.
- `inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal`, with `fundamentalDiagonal_separates` and `swappedDiagonal_separates`: two such elements `g, g'` that give the same diagonal to the conjugate of `z_b` satisfy `g⁻¹ g' ∈ M̃_I`, provided that diagonal takes different values on the two blocks of `I`. The two diagonals of the previous item have this property when `ϖ ^ n ≠ 1`.
- `norm_twist_mul_norm_centralCharacter`: let `ρ` be a nonzero representation with central character `ω`, and suppose that its twist by a character `χ` has a unitary central character (`UnitaryCentralCharacter`). Then `‖χ z‖ * ‖ω z‖ = 1` for every central `z`.
- `coveredLeviBlockRealPowerCharacter_of_blockScalar` and `coveredLeviBlockRealPowerCharacter_of_mulSingle` evaluate the real block determinant character `χ_α = coveredLeviBlockRealPowerCharacter B σ α` at an element lying over a block scalar matrix. Over the block scalar matrix with entries `c i`, its value is `∏ i, (|c i| ^ size i) ^ α i`. If only block `j` carries the entry `u`, the value is `(|u| ^ size j) ^ α j`. Here `|·|` is the normalized absolute value `LocalField.residueNormalizedAbsoluteValue F`.
- `maximalShapeFirst a` and `maximalShapeSecond a` are the two blocks of `maximalShape a`. `coe_blockScalar_mulSingle_first` and `coe_blockScalar_mulSingle_second` write the block scalar matrices with a single nontrivial entry as diagonal matrices.
- `norm_centralCharacter_conj_kpFundamentalCentral`, **norms of the central-character values on the full pieces**: let `ϖ ^ n ≠ 1`, and let `ρ` be a nonzero representation of `M̃_I` with central character `ω` whose twist by `χ_α` has a unitary central character. Let `g` project to a permutation matrix and conjugate `M̃_J` onto `M̃_I`, and put `y = g⁻¹ z_b g`. Then one of two cases holds:
  - `b = a`, the diagonal of `y` is that of `z_a`, and `‖ω y‖ * (|ϖ ^ n| ^ (a + 1)) ^ α₁ = 1`;
  - `b + 1 = s - a`, the diagonal of `y` is the swapped one, and `‖ω y‖ * (|ϖ ^ n| ^ (s - a)) ^ α₂ = 1`.

  Here `α₁` and `α₂` are the values of `α` at the two blocks.

## Proofs

For `diagonal_eq_of_commute_leviSubgroup`, the permutation matrix of the transposition of two coordinates in the same block lies in the block Levi subgroup. Conjugating the diagonal matrix by it exchanges the two entries (`GeneralLinear.permutation_inv_conj_diagonal`), and commutation forces them to be equal.

For `fundamentalDiagonal_conj_cases`, put `f k = fundamentalDiagonal ϖ b (w k)`. Since `g⁻¹ z_b g` commutes with `M̃_I` and the projection maps `M̃_I` onto the block Levi subgroup, the previous lemma shows that `f` is constant on the two blocks of `I`. The set `{k | f k = ϖ ^ n}` is the preimage under `w` of `{0, …, b}`, so it has `b + 1` elements. Being a union of blocks of `I` with `1 ≤ b + 1 ≤ s`, it is either the first block, so `b + 1 = a + 1`, or the second block, so `b + 1 = s - a`.

For `inv_mul_mem_kpStandardLevi_of_fundamentalDiagonal`, `g⁻¹ g'` projects to the permutation matrix of `w⁻¹ w'`. The equality of the two diagonals shows that this permutation preserves the level sets of the diagonal, and these level sets are the blocks of `I`. By `mem_leviSubgroup_iff_blockIndex`, the matrix then lies in the block Levi subgroup, so `g⁻¹ g'` lies in `M̃_I` by `mem_kpStandardLevi`.

For `norm_twist_mul_norm_centralCharacter`, a nonzero vector `v` gives `(χ z * ω z) • v` as the action of `z` in the twist, and a unitary central character has norm one.

For the block scalar values, the block projections of an element over a block scalar matrix are scalar matrices, whose determinants are `c i ^ size i` (`leviEmbedding_coveredLeviBlockProjection`).

For `norm_centralCharacter_conj_kpFundamentalCentral`, the two cases of `fundamentalDiagonal_conj_cases` show that `y` lies over the block scalar matrix with entry `ϖ ^ n` on the first, respectively second, block. The value of `χ_α` at `y` follows from the block scalar values, and `norm_twist_mul_norm_centralCharacter` applied to the central element `y` gives the stated product.

## Sources

Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), proof of Theorem VII.1.3, printed pp. 224–226. That proof decomposes the Jacquet modules of `i(ρ)` by the geometric lemma, citing Proposition VI.5.3, and compares the absolute value of the central character of `ρ` on the split component `A_M` of the maximal Levi with that of its conjugates. Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Proposition 6.10, printed p. 1081, apply Renard's VII.1.3 to the covers of `GL_r`.

On the cover, the central fundamental elements `z_b` replace the split component. This module computes the possible projections of their conjugates into the two-block covered Levi. For a representation whose twist by a real block determinant character has a unitary central character, it computes the absolute values of the central character at these conjugates. The real block determinant characters are the characters `ψ` with real values of Renard's proof.
