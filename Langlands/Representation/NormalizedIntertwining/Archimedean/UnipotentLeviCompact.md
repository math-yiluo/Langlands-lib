# Unipotent radical, Levi and compact factorization

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnipotentLeviCompact`.

For a block shape `B` of `N`, write `P_B = M_B U_B` for the standard (upper) block parabolic
subgroup of `GL_N(F)`, with Levi `M_B = ∏_i GL_{N_i}(F)` embedded block-diagonally by `ι` and
unipotent radical `U_B`, and `K = unitaryCompact F N`.

## Main statement

- `exists_unipotent_mul_levi_mul_compact g`: every `g ∈ GL_N(F)` is `g = u ι(m) k` with
  `u ∈ U_B`, `m ∈ M_B` and `k ∈ K`.

## Proof

The Iwasawa decomposition of the Library
(`PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact`) writes
`g = d v k` with `d` diagonal, `v` upper unipotent and `k ∈ K`. Both `d` and `v` are upper
triangular, so they lie in `P_B` (`mem_parabolic_of_isUpperTriangular`), and so does `p = d v`.
The Levi decomposition of `P_B` (`B.decomposition F`) writes `p` as its unipotent part times the
embedding of its Levi projection.
