# Proof of rational support and restriction of the orbital basis

`rationalGermSupport` proves `RationalGermSupportStatement`. Choose a clopen
neighbourhood of $c$ inside the complement of the finite closed set of labels
other than $c$. For any orbital test lift it through the given presentation and
cut the lift down to the inverse image of that neighbourhood. The difference
of the lifts vanishes on the fibre of $c$. By `OrbitalSpace.test_mem_vanishing`
its image vanishes near $c$, so every member of $D_c$ takes the same value on
the two images. The cut lift itself vanishes on each of the other labelled
fibres. Thus each basis vector labelled outside $c$ evaluates to zero on its
image.

Evaluate the basis expansion of a member of $D_c$ on the cut test. This gives
its expansion on an arbitrary test with every coefficient outside $c$ replaced
by zero. Applying `Module.Basis.repr_sum_self` shows the corresponding
coordinates were already zero. The family with label $c$ is independent by
inclusion in the ambient dual. Reindexing the truncated sum by that subtype
proves it spans $D_c$. Construct its basis by `Module.Basis.mk` and apply
`Module.Basis.repr_sum_self` to the reindexed sum to recover each restricted
coordinate.
