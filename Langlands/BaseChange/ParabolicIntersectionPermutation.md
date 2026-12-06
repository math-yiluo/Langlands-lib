# Finite parabolic conjugacy counts under reordering block sizes

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 7 (printed pp. 872–873), uses
equality of parabolic orders and of conjugacy-class intersection sizes
for two orderings of the same block sizes.

`parabolicIntersectionPermutation` proves both equalities over every
finite field. Fixed points of a matrix on the parabolic flag space
are its invariant flags. The dimension increments of these flags
are the ordered block sizes, so the adjacent-swap bijections give
equal fixed-point counts for the two orderings.

At the identity, the orbit-stabilizer formula then gives equality of
the parabolic orders. For an arbitrary element, counting the group
elements that move it into the parabolic gives the fixed-point count
times the parabolic order, and also the intersection size times the
centralizer order. Cancellation gives equality of the intersection
sizes.
