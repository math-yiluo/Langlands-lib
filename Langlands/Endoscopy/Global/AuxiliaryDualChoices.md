# Several presentations of a fixed maximal torus

A `Choice` records a simply connected cover as well as the actual torus and
its inclusion. `prescribe` uses this freedom to realize finitely many
conjugates of specified torus embeddings by one family of conjugators indexed
by choices. The torus, its map into the group, its cocharacters and their
Galois action stay fixed. Only the presentation of the cover may change.
This allows the same geometric torus to occur several times in the formulas
for a common dual model.

For a rational point of the cover, transport the group object along left
translation. The transported unit is that point, so distinct points give
distinct group objects. The isomorphism to the original group gives a new
covering map by `IsSimplyConnectedCover.iso_comp`. The identity comparison
of tori gives a conjugator between the embeddings by `DualModel.compare`.
Thus any prescribed conjugation can be realized at the new choice.

To see when sufficiently many presentations exist, suppose the cover has
finitely many rational points. The preimage torus in it then also has finitely
many rational points. Multiplication by their order vanishes on rational
points, hence as a morphism by torus density over an infinite field, reducedness
and separatedness. Base change gives the same identity on the geometric
cocharacter lattice, which is torsion-free. The lattice therefore vanishes.
By `dualModelCentre` the whole image of the dual torus is central. Its
self-centralization then implies commutativity of the dual group.

In the commutative case all conjugations act trivially. Otherwise each cover
has infinitely many rational points. Induction on the list of prescriptions
selects a new choice outside a finite set, adds it to the excluded choices
for the tail, and assigns its conjugator without disturbing earlier assignments.
