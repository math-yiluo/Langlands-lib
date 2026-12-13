# Compact representatives modulo ordered powers

For each block shape and positive integer `n`, `slopePowerSet` takes a product of block sets, scales by the uniformizer powers in the finite `slopeRemainderBox`, and embeds in the ambient general linear group. This set is compact for compact block sets by continuity of multiplication and the Levi embedding.

`exists_power_slope_reduction` gives compact sets, one per shape, such that every regular semisimple class in positive rank contains the product of a representative in one of these sets and the `n`th power of a block scalar with nondecreasing multiplicative valuations. The representative itself has a regular slope chamber diagonalization over a closed, valuation-compatible extension of local fields.

The proof refines `exists_slope_reduction`. Apply `exists_slope_conjugation` to obtain the initial ordered diagonalization and use `isRegularSemisimple_iff_injective_of_conj` for distinctness. For each shape, `exists_ordered_slope_floor` provides integer floors `k` and the bounds allowing `exists_isCompact_conj_of_charpoly` to put the scaled blocks into fixed compact sets. Conjugate within the Levi and transport the diagonalizer by `conj_leviEmbedding_conj`.

Write `k = n t + p` by `exists_power_slope_remainder`. Apply `translate_slope_floors` since ties in `p` are ties in both `t` and `k`. Scaling by the uniformizer to exponents `p − k` gives a regular chamber representative lying in `slopePowerSet`. Its missing factor has exponents `n t`, as required. The weak decrease of `t` gives the desired order on scalar valuations.
