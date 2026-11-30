# Iwahori contraction at block-ordered diagonal elements

Let `E` be a nonarchimedean local field with valuation `𝒱 = ValuativeRel.valuation E`,
let `B : BlockShape (m + 1)` be an ordered block shape of `m + 1`, and write
`B.coordinateBlock x` for the block containing the coordinate `x`. Let
`d : Fin (m + 1) → Eˣ` and let `g = Iwasawa.diagonalUnits d = diag(d₀, …, d_m)`.

`DiagonalIwahoriContractionStatement` asserts: if

- `𝒱 (d x) = 𝒱 (d z)` whenever `x` and `z` lie in the same block, and
- `𝒱 (d x) < 𝒱 (d z)` whenever the block of `x` comes strictly before the block of `z`,

then for every `a > 0` the principal congruence subgroup
`K = principalLevelOpenSubgroup E m a` (the matrices `≡ 1` modulo the `a`-th power of the
maximal ideal) satisfies
`IsIwahoriContraction K (B.unipotentSubgroup E) (B.leviSubgroup E)
(B.oppositeUnipotentSubgroup E) g`. In words, with `N`, `M` and `N̄` the upper block
radical, the block Levi and the opposite block radical:

- `g ∈ M`;
- every `k ∈ K` factors as `k = l m u` with `l ∈ K ∩ N̄`, `m ∈ K ∩ M`, `u ∈ K ∩ N`;
- `g (K ∩ N) g⁻¹ ⊆ K ∩ N`, `g⁻¹ (K ∩ M) g ⊆ K ∩ M` and `g⁻¹ (K ∩ N̄) g ⊆ K ∩ N̄`;
- for every `x ∈ N` some power satisfies `gʳ x g⁻ʳ ∈ K`;
- for every open subgroup `L` some power satisfies `g⁻ˢ (K ∩ N̄) gˢ ⊆ L`.

The valuation `𝒱` is multiplicative, so `𝒱 (d x) < 𝒱 (d z)` means `|d x| < |d z|`: the
absolute values of the diagonal entries are smallest on the first block and strictly
increase from block to block. For a position `(x, z)` strictly above the diagonal blocks,
`|d_x / d_z| < 1`, so conjugation `y ↦ g y g⁻¹`, which multiplies the `(x, z)` entry by
`d_x / d_z`, contracts the upper block radical `N`.
The theorem `diagonalIwahoriContraction` proves the statement for every universe level;
`diagonalUnits_isIwahoriContraction` is the same result with the hypotheses as arguments.

## Supporting lemmas

The module also contains, in the namespace `Langlands.GeneralLinear.BlockShape`,
entry-wise descriptions of the block subgroups in terms of `coordinateBlock`:
`apply_eq_zero_of_mem_parabolic`, `apply_eq_zero_of_mem_oppositeParabolic`,
`apply_eq_one_of_mem_unipotentSubgroup`, `apply_eq_one_of_mem_oppositeUnipotentSubgroup`,
`apply_eq_zero_of_mem_leviSubgroup` and `mem_leviSubgroup_of_apply_eq_zero` (a matrix
vanishing off the diagonal blocks lies in the block Levi). The lemmas
`coordinateBlock_lt_of_mem_unipotentSubgroup`,
`coordinateBlock_lt_of_mem_oppositeUnipotentSubgroup` and
`coordinateBlock_eq_of_mem_leviSubgroup` say where the deviation `y - 1` of an element of
`N`, `N̄` or `M` can be nonzero.

In `Langlands.Jacquet`:

- `diagonalUnits_conj_apply` and `diagonalUnits_conj_sub_one`: for a diagonal family `μ`,
  `(diag(μ) y diag(μ)⁻¹)_{xz} - δ_{xz} = μ_x μ_z⁻¹ (y_{xz} - δ_{xz})`.
- `diagonalUnits_conj_mem_principalLevelSubgroup`: if
  `𝒱(μ_x μ_z⁻¹) 𝒱(y_{xz} - δ_{xz}) ≤ 𝒱(ϖ)ᵃ` and the same for `y⁻¹`, for all `x z`, then
  `diag(μ) y diag(μ)⁻¹` lies in the principal level `a`; here `ϖ` is a uniformizing element
  (`Iwasawa.IsUniformizingElement`).
- `diagonalUnits_conj_mem_of_support`: the same conclusion for `y` of level `b`, when the
  deviations of `y` and `y⁻¹` vanish outside a set of positions `S` on which
  `𝒱(μ_x μ_z⁻¹) 𝒱(ϖ)ᵇ ≤ 𝒱(ϖ)ᵃ`.
- `valuation_mul_inv_lt_one`, `valuation_mul_inv_eq_one`, `valuation_ratio_pow` and
  `valuation_ratio_inv`: valuations of ratios of entries of `μ`, `μʳ` and `μ⁻¹`.
- `eventually_pow_mul_le`: if `ρ ≤ 𝒱(ϖ)` then for every `t` and `a`,
  `ρʳ 𝒱(t) ≤ 𝒱(ϖ)ᵃ` for all large `r`.

## Proof

Fix a uniformizing element `ϖ` (`Iwasawa.exists_isUniformizingElement`). By the hypotheses,
the ratio `𝒱(d_x d_z⁻¹)` equals `1` when `x` and `z` lie in one block, and is below `1`,
hence at most `𝒱(ϖ)` (`SphericalCyclicity.val_lt_one_iff_le_uniformizer`), when the block of
`x` precedes that of `z`.

- `g ∈ M` because a diagonal matrix vanishes off the diagonal blocks.
- The factorization is `BlockShape.principalLevelSubgroup_iwahoriProduct_surjective`.
- Upper part: conjugation by `g` stays in `N` because `M` normalizes `N`
  (`leviSubgroup_le_normalizer_unipotentSubgroup`); the deviations of `u ∈ N` and `u⁻¹` are
  supported strictly above the diagonal blocks, where the ratio is at most `1`, so the
  conjugate stays in level `a` by `diagonalUnits_conj_mem_of_support`.
- Levi part: `g⁻¹ y g = diag(d⁻¹) y diag(d⁻¹)⁻¹`; the deviations are supported in the
  diagonal blocks, where the ratio is `1`.
- Lower part: the same, with support strictly below the diagonal blocks, where the ratio
  `𝒱(d_z d_x⁻¹)` for `diag(d⁻¹)` is at most `1`.
- Exhaustion: for `x ∈ N`, `gʳ = diag(dʳ)` and the ratio at an upper position is
  `𝒱(d_x d_z⁻¹)ʳ ≤ 𝒱(ϖ)ʳ`. By `eventually_pow_mul_le`, for each of the finitely many
  positions the scaled deviations of `x` and `x⁻¹` are eventually at most `𝒱(ϖ)ᵃ`
  (`Filter.eventually_all`), and `diagonalUnits_conj_mem_principalLevelSubgroup` applies.
- Contraction: given an open subgroup `L`, choose `a' > 0` with the principal level `a'`
  inside `L` (`exists_pos_principalLevelOpenSubgroup_subset`). For `l ∈ K ∩ N̄`,
  `g⁻ᵃ' l gᵃ' = diag((dᵃ')⁻¹) l diag((dᵃ')⁻¹)⁻¹`, and at a lower position the ratio is
  `𝒱(d_z d_x⁻¹)ᵃ' ≤ 𝒱(ϖ)ᵃ'`; since `𝒱(ϖ)ᵃ ≤ 1` the conjugate lies in level `a'`, uniformly
  in `l`.

## Source

Casselman, *Characters and Jacquet Modules*, Math. Ann. 230 (1977), §2, printed p. 102:
for a regular semisimple element `g` with its parabolic `P_g = M_g N_g`, Lemma 2.1
(attributed to Deligne) gives a decreasing basis of compact open subgroups `K_i` with
`K_i = N̄_i M_i N_i`, `g N_i g⁻¹ ⊆ N_i`, `g M_i g⁻¹ = M_i`, `g⁻¹ N̄_i g ⊆ N̄_i`, and
contraction of compact open subgroups of `N` by powers of `g` and of `N̄` by powers of
`g⁻¹`. The statement here is a derived split case for `GL_{m+1}`: the subgroups are the
positive principal congruence subgroups and the element is a diagonal matrix whose
absolute values are constant on each block and strictly increase from block to block
(it need not be regular). The proof above is elementary and does not follow Deligne's.
