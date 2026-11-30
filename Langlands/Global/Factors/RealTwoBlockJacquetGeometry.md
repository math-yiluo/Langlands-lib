# Borel Iwasawa coordinates and the real two-block parabolic

Module `Langlands.Global.Factors.RealTwoBlockJacquetGeometry`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `kpart`, `bpart` are the Iwasawa coordinates of `RealIwasawa`: `g = bpart g · kpart g`
with `bpart g` upper triangular with positive diagonal and `kpart g` orthogonal.

## Contents

- `normalizedAbs_real`, `leviModulus_eq`: over `ℝ`, `δ_P(m) = |det m₁|^(t+1) / |det m₂|^(r+1)`.
- `kpart_eq_of_mul`, `bpart_eq_of_mul`: uniqueness of the coordinates of `b k`. Consequences:
  `kpart_mul_unitary`, `bpart_mul_unitary` (right orthogonal translation) and `kpart_upper_mul`,
  `bpart_upper_mul` (left multiplication by an upper triangular matrix with positive diagonal).
- `bpart_mem_parabolic`, `leviOf g`: `bpart g` lies in the parabolic, and `leviOf g` is its Levi component. `leviOf_mul_unitary`.
  `heightPower_eq_leviOf`: `H(g)^s = exp((s/N) log δ_P(leviOf g))`, from `heightPower_mul` of
  `TwoBlockJacquetHeight`.
- `index_val_lt_iff`, `index_val_lt_of_lt`, `index_surjective`, `fin_blocks`: positions of the blocks.
- `isPosUpper_leviEmbedding`, `leviEmbedding_mem_unitaryCompact`: block diagonal matrices of upper
  triangular blocks with positive diagonal, or of orthogonal blocks, have the same property.
- `isPosUpper_of_mem_unipotentSubgroup`, `leviOf_unipotent_mul`: left multiplication by the unipotent
  radical does not change `leviOf`.
- `leviBpart`, `leviKpart`, `leviBpart_mul_leviKpart`, `leviKpart_mem`, `isPosUpper_leviBpart`,
  `leviEmbedding_mul_eq`, `bpart_leviEmbedding_mul`, `leviOf_leviEmbedding_mul`, `kpart_leviEmbedding_mul`: for a Levi element
  `m` and orthogonal `k`, the Iwasawa coordinates of `m k` are the blockwise coordinates of `m`, with
  the blockwise orthogonal factor multiplied into `k`.

The content is internal to the formalization of the local two-block Jacquet integral.
