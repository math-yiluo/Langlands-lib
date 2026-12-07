# The flat weight of a block shape

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockFlatWeight`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field) and `B` a block shape of `N`. A flat weight of `B`
(`FlatWeight F B`, module `PrincipalSeriesFlatSection`) is a family of smooth real functions
`L_i` on `GL_N(F)` with `L_i(u m k) = log |det m_i|_F` for `u` in the unipotent radical of the
block parabolic, `m` in the block Levi and `k ∈ K = O(N)` or `U(N)`. Here `|x|_F = |x|^{[F:ℝ]}`
is the normalized absolute value (`normalizedDeterminantAbs`). Its weight of exponent `t ∈ ℂ^m` is
`h_t = exp(∑_i t_i L_i)`. The module `BorelFlatWeight` constructs the flat weight `L̃_p` of the
Borel subgroup (the shape `singletons N`) from Gram determinants of the bottom rows of `g`.

This module sums the Borel weights over the coordinates of each block. The result is a flat weight
of `B`. Its weight of exponent `t` is the Borel weight of the refined exponent
`t̃_p = t_{block of p}` (`singletonParameter B t`, module `TransferCombinatorics`).

## Main statements

- `blockLogWeight B i g = ∑_{q} L̃_{index_B(i, q)}(g)`, the sum of the Borel logarithmic weights
  (`BorelFlatWeight.logWeight`) over the coordinates of block `i`. `smooth_blockLogWeight`: it is
  smooth.
- `blockLogWeight_iwasawa B i u m k`: for `u` in the unipotent radical of `B`, `m` in the block
  Levi and `k ∈ K`, `blockLogWeight B i (u m k) = log |det m_i|_F`.
- `blockFlatWeight F B : FlatWeight F B`, with `L_i = blockLogWeight B i`.
- `blockFlatWeight_toFun B t`: the weight of exponent `t` of `blockFlatWeight F B` is the weight
  of exponent `singletonParameter B t` of `borelFlatWeight`, as functions on `GL_N(F)`.

## Proofs

`blockLogWeight_iwasawa`: by the blockwise Iwasawa decomposition (`exists_blockIwasawa`, module
`LeviWeightBound`), `m = a v k'` with `a` diagonal, `v` upper unitriangular and `k' ∈ K`, and
`|det m_i| = ∏_q |a_{i,q}|`. The radical of `B` consists of upper unitriangular matrices
(`unipotentSubgroup_le_upperUnipotent`), and conjugation by a diagonal matrix preserves them
(`diagonalUnits_conj_mem_upperUnipotent`, module `AdjacentLanding`). Hence
`u m k = a (a⁻¹ u a v) (k' k)` is an Iwasawa decomposition for the Borel subgroup. There
`L̃_p = [F:ℝ] log |a_p|` (`logWeight_diagonalUnits_mul`). Summing over block `i` gives
`[F:ℝ] log ∏_q |a_{i,q}| = [F:ℝ] log |det m_i| = log |det m_i|_F`.

`blockFlatWeight_toFun`: the exponent `∑_i t_i ∑_q L̃_{index(i,q)}` is a sum over the pairs
`(i, q)`. The standard numbering `B.indexEquiv` turns it into the sum over the coordinates `p`
of `t_{block of p} L̃_p` (`Fintype.sum_sigma`, `Fintype.sum_equiv`).
