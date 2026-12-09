# Conjugacy to a θ-stable Cartan subalgebra

`exists_thetaStableCartan_conj` gives a conjugate under the zero group
of each Cartan Lie algebra that is stable under the Cartan involution,
for groups of inner type. This is the conjugacy in Wallach,
*Real Reductive Groups I* (1988), 2.3.3, p. 57.

Choose an element of the Cartan whose adjoint kernel is the Cartan.
Its left multiplication operator is semisimple, so its adjoint orbit
is closed. Minimize the involution trace norm on this orbit. The
centralizer of a minimizing representative is stable under the
involution and is the conjugate of the original Cartan. The split
component acts trivially on the Lie algebra, so the split-component
product realizes this conjugation by an element of the zero group.

`cartanWeylGroupConjEquiv` lifts conjugation of Cartan subgroups and
their normalizers to the quotient. Applying it to a θ-stable
representative gives `finite_cartanWeylGroup_of_innerType`, the
finiteness used in Wallach, 2.4.3, p. 62.
