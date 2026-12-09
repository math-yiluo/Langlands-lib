# Recovering a Cartan Lie algebra from its subgroup

`cartanAdjointStabilizer` is the subgroup of the zero group that preserves a
given Lie subalgebra under the adjoint action. For an abelian Cartan subalgebra
of a group of inner type, `cartanAdjointStabilizer_eq_normalizer` identifies
this stabilizer with the normalizer of the Cartan subgroup. This explains the
agreement between the descriptions of the real Weyl group in
`CartanSubgroupStatement` and Wallach, *Real Reductive Groups I* (1988),
2.4.3, printed p. 62. The Cartan subgroup is the pointwise stabilizer of the
Lie subalgebra, as in Wallach 2.3.6, printed p. 59.

The split-component direct product first shows that each Lie algebra
element is the sum of an element of the Lie algebra of the zero group and
an element of the split centre. In the proof, the split factor of the
exponential is itself an exponential of a central Lie element. Removing
that factor puts the remaining exponential in the zero group. The
time-one exponential criterion then puts its Lie algebra element in
`lieZeroGroup`.

A Cartan subalgebra contains the centre by self-normalization. Thus each
element of the Cartan Lie algebra has such a decomposition within it. In
the abelian case, the one-parameter subgroup of the zero-group summand
lies in the Cartan subgroup. An element fixed by the Cartan subgroup
commutes with these exponentials. Differentiating at zero shows that it
commutes with the zero-group summands, and it also commutes with the
central summands. Self-normalization then puts that element in the
Cartan subalgebra. This is `mem_iff_fixedBy_cartanSubgroup`.

The Cartan subgroup construction is equivariant under conjugation by
the zero group. This gives one inclusion in the normalizer comparison.
For the other inclusion, the common fixed Lie algebra of the subgroup
equals the Cartan Lie algebra, so a normalizing element and its inverse
preserve the Cartan Lie algebra.
