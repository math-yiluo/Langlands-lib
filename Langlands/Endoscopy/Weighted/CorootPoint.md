# Detecting a root by its projected coroot

The transverse calculation in Halleck-Dubé, Lemma 16.22, pp. 163–164,
uses a coroot projected to the base Levi flat. The following consequences
of the invariant metric explain how to use this direction in the original
and induced relative root systems.

`InvariantCut.corootPoint` projects the coroot vector orthogonally onto
the fixed flat of the base cut and regards it as a vector in the fixed
space of the torus. For a larger cut `N`, `corootPoint_mem_iff` says
that this point is in its relative space precisely when `N` contains
the root. The forward implication first adds back the discarded component,
which is perpendicular to the base flat and hence to the smaller flat
of `N`. In `root_of_coroot_mem`, the resulting orthogonality puts all
center relations for the singleton root in the orthogonal complement
of the flat of `N`. The Galois differences already lie there, and the
coroot supplies the remaining generator. `InvariantFrame.relation_space`
and double orthogonal complementation give the inclusion of flats,
so `flat_le_iff` gives root membership. The reverse implication uses
`PairedInterval.projectedCoroot_mem`. The calculation takes place in
the full Euclidean space via `relativeFlat_eq_map`.

`InducedDatum.vector_coroot` compares actual vectors under induction
by evaluating on integral characters and extending to the rational
character space. `corootPoint_val` identifies their projections as well.
The induced base flat is the flat of the inducing root set by `flat_push`
and `push_base`. The finite relative center index in the ellipticity
hypothesis identifies this flat with the original base flat by
`InvariantFrame.center_index_iff`.
