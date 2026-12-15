# The right order of the period lattice

Let the level of the chart underlying a Harris test datum agree with the
hyperspecial stabilizer of the reference lattice. The theorem
`periodRightOrder_eq` identifies the underlying module of `periodRightOrder`,
the algebra of right multipliers preserving the extended reference lattice,
with `testOrder`, the module cut out by integrality in every geometric matrix
coordinate.

This comparison follows from integral Frobenius descent. To check a right
multiplier on the period lattice it suffices to check the images of lattice
vectors from the base field, since those vectors generate over the period
integers. Frobenius fixes each generator, and preserves both the lattice
and its right order. The intersection of the extended lattice with the base
space recovers the original lattice by self-duality of the trace form and
the norm criterion for integrality on base scalars. This also identifies
the restriction of the right order with the original right order.

On the matrix side, the geometric chart extends the chart over the rational
completion. Every place over the prime occurs among the embedding labels,
and its embedding detects integrality, so `base_mem_testOrder` recovers the
chart order. The two restrictions agree by `referenceRightOrder_eq`.
Applying `periodOrder_le` to each inclusion now gives equality, using
`frobenius_mem_testOrder` for stability on the matrix side.
