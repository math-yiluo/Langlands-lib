# Module sheaf sections on a disjoint open cover

`subsingleton_bot` states that a sheaf of modules on a topological space has
at most one section on the empty open. The empty open is the union of the
empty family, and unique gluing for that family gives uniqueness.

Let `U : I → Opens X` be a family of pairwise disjoint opens and `F` a sheaf
of `R`-modules on `X`. `disjointCoverSectionsIso U hU F` is the linear
isomorphism from the sections of `F` on `iSup U` to the product of its
sections on the members `U i`, given by the restriction maps
(`disjointCoverSectionsIso_hom_apply`). Every family of sections on the
members is compatible: for `i = j` the two restrictions agree, and for
`i ≠ j` the intersection is empty, so the target has at most one element.
Unique gluing then makes the restriction map bijective.

`disjointCoverSectionsIso_natural` records that this isomorphism commutes
with morphisms of sheaves, by naturality of the restriction maps.
