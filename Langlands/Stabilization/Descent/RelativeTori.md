# Open subgroups for a two-term complex of tori

For a morphism \(g:B\to C\) of tori over a number field \(F\),
`RelativeTori.pair` forms the complex \([1\to B\to C]\) ending in
degree zero. The left coefficient remains trivial after passage to adelic
classes (`left_subsingleton`). Write \(Q\) for the degree-zero
hypercohomology of the complex of adelic classes, with the topology
from `ThreeTori.classEdge`.

`finiteIndex_of_open` proves that any open subgroup \(H\) of \(Q\)
has finite index. `representatives` gives a finite, hence compact,
subset \(R\subset Q\) such that for every \(x\in Q\) some \(y\in R\)
satisfies \(x/y\in H\). This gives a way of choosing the compact
representatives used in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, VII.6.6, pp. 848–849, once openness has been proved
for the particular subgroup there.

The map from the trivial torus to \(B\) is a closed immersion. It remains
finite after base change, so the maps of cocharacters at all finite
Galois levels are injective. `ClassEdgeIndex.finiteIndex` therefore
gives finite index of the image of \(C(\mathbb A_F)\) in \(Q\).
The preimage of \(H\) contains a neighbourhood of the identity by
continuity. `ThreeTori.finiteIndex_of_classEdge` then applies the
finite-index theorem for open subgroups of adelic torus points containing
the rational points. Finally, the image of a section of \(Q\to Q/H\)
gives \(R\).
