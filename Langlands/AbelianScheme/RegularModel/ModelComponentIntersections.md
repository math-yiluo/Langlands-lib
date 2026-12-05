# Intersections of distinct closed-fibre components

`modelComponentIntersection_eq_finrankΓ` computes the degree of the
dual component ideal restricted to a distinct component. The
restricted ideal is locally principal by pullback. It is nonzero
because distinct irreducible components do not contain one another,
and hence is invertible on the integral component.

The intersection is finite over the residue field. The
Euler-characteristic identity for tensoring with the dual of the
ideal computes its degree as the dimension of the functions on the
intersection. This dimension is nonnegative, and is positive
precisely when the components meet.

`modelComponentIntersection_symm` uses the symmetry isomorphism of
the scheme-theoretic intersection and the agreement of its two
maps to the residue field. Both computations agree with the
intersection formula of the Stacks Project, *Semistable Reduction*,
Lemmas 9.6 and 9.7 (0C64 and 0C66, pp. 36–37).

`connected_intersectionGraph_of_modelComponents` identifies the
supports of these positive entries with the incidences in the
finite closed cover by irreducible components. A chain in this
cover gives a walk in the intersection graph. Thus the
connectedness of the fibre gives the connectedness required of
a numerical type.

When the intersection degree is the constant-field degree of a
component, the map from its constants to the global functions of
the intersection is an isomorphism by dimension and injectivity.
The other component's constants map into this field. The intersection
is a rational point of the first component over its constants, cut
out by a Cartier ideal. The maximal ideal of the local ring there
is principal and nonzero, so the local ring is regular.
