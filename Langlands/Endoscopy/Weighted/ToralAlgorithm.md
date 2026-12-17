# Successive leading terms and Weyl descent

Use the graph `HasToralLabel` of the successive reductions in
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.1, pp. 1809–1811. The ambient root indices
initially form the full set. After each leading vector one keeps just
the active roots on which it vanishes.

## Lists

For active roots $S$, `derivedToral S k` consists of the maps
$X\to k$ killing all characters fixed by their reflections. On the
character lattice the fixed condition is vanishing of the pairings
with those coroots, since each root is nonzero and the lattice is
torsion free. The annihilator of these fixed characters in the
cocharacter lattice is the intersection with the rational span of the
coroots. Both annihilators are saturated, so one can extend a basis of
the fixed characters to an integral basis. The dual basis then gives
the stated kernel description after passing to $k$.

`ToralAdmissible` implements conditions (i)–(v) in §7.1. Depths are
strictly increasing with denominators prime to the residue characteristic.
In `ToralFlag` the current vector must be nonzero and lie in the preceding
space, initially the entire toral space. At each step the new derived
space is a proper subspace. Ending with no active roots gives the zero
derived space. In particular the empty list requires the root system
to be empty. For a nonempty active set its derived space contains the
line of a primitive vector in the direction of any active coroot, so
cannot be zero.

`ToralAlgorithmStatement` asserts existence of an admissible list for
each ambient regular vector and uniqueness among **all** lists in the
graph. This version isolates the algebraic hypothesis that the order
of the ambient Weyl group is a unit in $k$. It uses the additive
reductions of `GradedField`, without a lifting assumption. The order
of every reflection subgroup divides the ambient order by subgroup
inclusion and passage to the image on the character lattice, as proved
in `leviWeyl_card_dvd`. This is the divisibility needed to average in
the successive projections. The module states the algorithm theorem.

## Change of representative

The module proves equivariance directly. Evaluating after an automorphism
of the datum on the transported root recovers evaluation on the original
root. Thus the remaining root set is the image of the old one.
Leading terms commute with precomposition on characters. The equalities
on active roots and vanishing on fixed characters also transport because
the automorphism intertwines the reflections. Induction on the list
now gives `ToralSteps.weyl`. Every element of `leviWeyl` comes from
an automorphism of the datum, so `HasToralLabel.weyl` follows.

Consequently `hasOrbitLabel_iff` allows the toral representative to be
held fixed. To do so, move the list by the element carrying the old
representative to the desired one. With the algorithm theorem as
hypothesis, `orbitLabel_of_algorithm` obtains the unique label orbit
by applying uniqueness at that fixed vector. These statements precede
the further Galois fixed-point condition.
