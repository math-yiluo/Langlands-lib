# Upper-unipotent coordinates at a simple reflection

`upperSLTransvection h t` is the upper unipotent special-linear transvection
with entry `t` in the slot `(i, j)`, for `i < j`; in the adjacent slot
`(i, i + 1)` it has entry `t` (`upperSLTransvection_adjacentEntry`). The
adjacent upper entry of an upper unipotent matrix is additive under
multiplication (`GeneralLinear.UpperUnipotent.adjacentEntry`). Multiplying on
the left by the inverse of the transvection with that entry therefore leaves a
factor with zero in the adjacent slot.

Conjugation by the signed adjacent permutation `simpleWeylMatrix i` sends this
factor back to the upper unipotent subgroup
(`simpleWeyl_inv_conj_mem_slUpperUnipotent`). Indeed, the only strict upper
slot that can move below the diagonal is that same slot, and the diagonal
scalars of the signed permutation preserve zero entries. Conjugation by a
diagonal matrix also preserves the upper unipotent subgroup
(`diagonal_inv_conj_mem_slUpperUnipotent`).

`slUpperUnipotent_adjacent_factor` combines these: every upper unipotent `u`
is a transvection in the adjacent slot times a factor `v₀`, with
`v₀ * simpleWeylMatrix i = simpleWeylMatrix i * v₁` for an upper unipotent `v₁`.
This is the factorization used to move the remaining unipotent past the simple
Weyl lift.
