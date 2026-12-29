# Relabeling integral simple-root data

The two fields in a comparison of leading terms can live in different universes.
The integral simple-root operators must give the same matrices over both fields,
including the signs from the negative simple roots. This module supplies a
change of labels for `GroupScheme.SplitExistence.SimpleRootData` that keeps
all of these operators literally unchanged after identifying the labels.

`Leading.relabel` starts with data in a common larger universe, an equivalence
of character lattices and a bijection of simple roots preserving the roots and
the coroot functionals. It transports the weights and the positive functional
along the equivalence and reindexes both families of divided powers. To obtain
the required homomorphisms on `SL₂` over a ring in the smaller universe,
it lifts the ring using `ULift`, applies the given homomorphism, and returns
the matrix along the inverse ring equivalence. The root and pairing identities
transport the torus, reflection and commutator formulas.

`Leading.relabel_word` applies the recursions defining the integral Weyl
products and inverse products. Each simple factor uses the original divided
powers under the new label, so induction gives equality over the integers.
This is an internal comparison for the word model of a split chart.

For two pinnings with Levi coordinates for the same roots and the same word
labels, `dataFor` makes the comparison explicit. The index maps agree on
simple labels, so the two Levi coordinate formulas for roots and pairings
give the hypotheses of `relabel`. The resulting weights in the original
lattice agree by cancellation of the coordinate equivalences. In
`dataFor_word`, equality of the two products and of the starting simple
operator gives equality of `wordMatrix` for every root.
