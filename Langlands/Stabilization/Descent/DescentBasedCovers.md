# Comparing the simply connected derived covers

`DescentBasedCoversStatement` concerns a pinned connected reductive group
$H$ over a field of characteristic zero. The geometric torus coordinates
in `Nonstandard.Pinned` use the algebraic closure of the field. The first
assertion asks for a simply connected cover of the derived subgroup whose
signed root indexing identifies the prescribed simple systems.

For two such covers $X$ and $X'$, the comparison runs from the source of
$X$ to that of $X'$. Its group isomorphism over the base field commutes
with the maps to $H$. It carries the indicated tori to one another, with
integral cocharacter isomorphism $a_*$ satisfying $X'_* a_* = X_*$.
The latter equation also holds after tensoring with the rationals, as
needed when comparing projection squares. `TorusPairIso` imposes no
additional requirement on the choice of root vectors.

This is an internal cover lemma. Its two parts arise from the construction
of a compatible pinning as in `DiagramDerivedCover.nonempty_based` over
the separable closure, and the uniqueness of the simply connected cover
over the derived subgroup. The two cocharacter maps have common image the
coroot lattice of $H$. This file states the result.
