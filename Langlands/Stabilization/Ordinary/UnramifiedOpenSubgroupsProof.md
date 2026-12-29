# Finiteness for prescribed ramification and bounded index

`unramifiedOpenSubgroupsFinite` proves
`Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroupsFiniteStatement`.
For any choice of compatible local closure maps, only finitely many open
normal subgroups of the absolute Galois group of a number field have
index at most $N$ and contain the images of local inertia at all finite
places outside a given finite set of places.

First, `finite_unramified_subgroups` proves the result for number fields
in any universe with an embedding $\overline F\to\overline{F_v}$ over
$F$ for each finite place $v$. The restriction homomorphism is
`Langlands.Galois.decompositionMonoidHom`. Only a finite set $S$ of
finite places is excluded.

Send a subgroup $U$ in the specified set to its fixed field
$E=\overline F^U$. Openness implies closedness, so the fixing subgroup
of $E$ is exactly $U$ by `InfiniteGalois.fixingSubgroup_fixedField`.
The open and normal subgroup criteria in infinite Galois theory ensure
that $E/F$ is finite and Galois. Its degree is the subgroup index.

For each $v\notin S$, the inertia hypothesis gives ramification index
one at every prime of $E$ above $v$ by `ramificationIdx_of_inertia_le`.
The trace and ideal argument in `UnramifiedDiscriminantBound` now gives
a bound on $|\operatorname{disc}(E)|$ depending only on $F,S,N$.
Hermite's theorem `NumberField.finite_of_discr_bdd` gives a finite set
of intermediate fields of $\overline F/\mathbb Q$ containing all the
fields obtained this way. Restriction of scalars to $\mathbb Q$ is
injective on intermediate fields over $F$. Recovery of $U$ from $E$
therefore proves finiteness of the original set.

For the stated result, take the inverse image of the exceptional set
under inclusion of the finite places and use the embeddings
`ClosureMap.fieldEmbedding`. The identity `ClosureMap.fieldEmbedding_res`
identifies the restrictions along these embeddings with the prescribed
maps on absolute Galois groups.
