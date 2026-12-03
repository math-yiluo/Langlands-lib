# Strict contraction of principal congruence subgroups by block scalars

Module `Langlands.Group.GL.PrincipalLevelStrictContraction`.

For a block shape `B` of `n` and units `a i` attached to its blocks, `B.blockScalar k a` is the block diagonal matrix with the scalar `a i` on block `i`. Conjugation by it multiplies the `(i, j)` block of a matrix by `a i / a j` (`blockScalar_conj_apply`). The module turns this into level estimates for principal congruence subgroups and into convergence of powers.

## Declarations

- `EntriesIn O I g`: for a subring `O` of a field `k` and an ideal `I` of `O`, every entry of `g - 1` is the image of an element of `I`.
- `BlockShape.entriesIn_upper_conj`: if every forward ratio `a i / a j` (`i < j`) is the image of an element of an ideal `J`, and `g` lies in the standard block radical with `EntriesIn O I g`, then the conjugate `blockScalar a * g * (blockScalar a)⁻¹` satisfies `EntriesIn O (J * I)`.
- `BlockShape.entriesIn_lower_inv_conj`: the same for the opposite radical and the inverse conjugation `(blockScalar a)⁻¹ * g * blockScalar a`.
- `BlockShape.blockScalar_conj_mem_principalLevel` and `BlockShape.blockScalar_inv_conj_mem_principalLevel`: over a field with a valuative relation, take forward ratios in the `e`-th power of the maximal ideal of the valuation ring. Then conjugation moves an element of the standard radical, and inverse conjugation moves an element of the opposite radical, from the principal congruence subgroup `Conductor.principalLevelSubgroup k s b` to the principal congruence subgroup of level `e + b`.
- `exists_uniformizer_pow_mem_maximalIdeal_pow`: the `e`-th power of a uniformizing element is the image of an element of the `e`-th power of the maximal ideal.
- `BlockShape.tendsto_blockScalar_pow_conj`: if `a i = ϖ ^ k i` for a uniformizing element `ϖ` and integers `k i` that strictly decrease along the blocks, then for every element `g` of the standard block radical the conjugates `(blockScalar a) ^ t * g * ((blockScalar a) ^ t)⁻¹` tend to the identity as `t → ∞`.

## Proofs

Write the matrix indices as pairs of a block and a position in the block. The conjugated entry is the block ratio times the original entry. On a forward pair of blocks the ratio contributes the ideal `J`. On a diagonal block the radical has the identity matrix, so the entry of the difference with the identity is zero. On a backward pair the radical entry is zero. The opposite radical exchanges the roles of forward and backward pairs. Membership in a principal congruence subgroup asks for entry conditions on the matrix and its inverse (`Conductor.mem_principalCongruenceSubgroup_iff`). The inverse of the conjugate is the conjugate of the inverse, which again lies in the radical. The ideal `𝔪 ^ e * 𝔪 ^ b` is `𝔪 ^ (e + b)`, and the uniformizer generates the maximal ideal (`Conductor.maximalIdeal_eq_span_jacquetUniformizer`).

For the convergence, the `t`-th power of the block scalar has entries `ϖ ^ (k i * t)`. The forward ratios are `ϖ ^ ((k i - k j) * t)` with `k i - k j ≥ 1`, and these tend to zero (`CuspidalSupport.LeviAdmissibility.tendsto_zpow_uniformizer`). The other entries are constant. Convergence in the general linear group is checked on the matrix and its inverse (`CuspidalSupport.LeviAdmissibility.tendsto_units_one`), and the inverse of the conjugate is the conjugate of the inverse.

## Sources

These are the contraction properties of dominant elements of a maximal split torus on compact open subgroups with Iwahori factorization, as in Renard, *Représentations des groupes réductifs p-adiques* (French version of 9 July 2026), Theorem V.5.2 (ii)–(iv), printed p. 123, for `GL_n` and its standard block parabolics. The module works over any field with a valuative relation for the level estimates, and over a field whose topology is given by the valuation for the convergence.
