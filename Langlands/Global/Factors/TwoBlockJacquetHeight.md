# The local two-block height on parabolic Iwasawa factorizations

Module `Langlands.Global.Factors.TwoBlockJacquetHeight`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet`. It states no `Prop`-valued statement.
It proves lemmas for `K = ℝ` or `ℂ` (any `RCLike K`) about the definitions of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md).
The block shape is `blockShape r t`, with blocks of sizes `r + 1` and `t + 1` in
`GL_(r+t+2)(K)`.

## Contents

- `index_zero_val`, `index_one_val`, `index_zero_eq`, `index_one_eq`: the first block occupies the
  positions `0, …, r` and the second block the positions `r + 1, …, r + t + 1`. `block_cases`: a
  block index is `0` or `1`. `sum_blocks`: a sum over all positions splits into the two block sums.
- `mem_parabolic_of_isUpperTriangular`: invertible upper triangular matrices lie in the parabolic.
  `parabolic_lower_zero`: an element of the parabolic has zero lower left block.
- `normalizedAbs_mul`, `normalizedAbs_pos`, `leviModulus_pos`, `leviModulus_mul`: the normalized
  absolute value and the modulus `δ_P` are multiplicative and positive.
- `levi_zero_unitary`, `levi_one_unitary`: if `q` lies in the parabolic and is unitary, its first
  diagonal block `A` satisfies `A* A = 1` and its second diagonal block `D` satisfies `D D* = 1`.
  The lower left block of `q` vanishes, so the corresponding entries of `q* q = 1` and `q q* = 1`
  only involve `A` and `D`. `norm_det_eq_one_of_star_mul` then gives `‖det A‖ = ‖det D‖ = 1`, and
  `leviModulus_eq_one_of_mem_unitaryCompact` gives `δ_P(q) = 1`.
- `heightPower_mul`: for `p` in the parabolic and `k` unitary,
  `heightPower K r t s (p k) = exp((s/N) log δ_P(p))` with `N = r + t + 2`. The definition of
  `heightPower` uses a chosen factorization `p₀ k₀` of the same element. Then `p⁻¹ p₀ = k k₀⁻¹` lies in
  the parabolic and is unitary, so its modulus is `1`, and multiplicativity gives
  `δ_P(p₀) = δ_P(p)`.

This is the well-definedness of Shahidi's height `H(g)^s` recorded in the paired page of the
statement module. It is internal, and no literature result is formalized beyond that remark.
