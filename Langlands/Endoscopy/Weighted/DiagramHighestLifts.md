# Orthogonal lifts of the highest restriction

The reflection argument for the comparison motivated by Mœglin–Waldspurger
I.6.3 (13) uses a tuple of orthogonal coordinates. In a folded pair the
coordinate is the highest root. This module derives the required lattice
facts for the ambient diagram.

For an indivisible restriction $r$, `highestLifts` takes the absolute lifts
of $2r$ if that restriction occurs, and the lifts of $r$ otherwise. The
set is a nonempty fibre. `highestTwist` restricts the diagram permutation
to this fibre. `highest_norms` shows that summing over it gives the original
root and coroot norms, using the two sum identities for doubled fibres.

`highest_orthogonal` excludes a nonzero off-diagonal Cartan entry. The
fibre bounds would make it $-1$, and reflection would produce a root
restricting to twice the highest restriction. This contradicts maximality
in the ordinary case and indivisibility of the half of any doubled
restriction in the folded case.

In the folded case `choose_parts` chooses two simple summands per highest
lift in the wall chamber. The choice itself is independent of the chamber.
Disjointness of the pairs ensures that first summands are distinct and
none is a second summand. `highest_sections` applies the two sections of
`DiagramWallBase` to the first summands. Extension by one gives the value
one on every second summand, so multiplication gives the prescribed value
on each highest root and likewise on each highest coroot. For an ordinary
fibre the two sections apply directly. The result holds for any injective
indexing of a subfamily and any commutative group of values.
