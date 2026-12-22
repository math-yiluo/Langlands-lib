# Mapping basic cocycles of tori

`mapBasicTorus` implements the map on representatives used in
`IsKottwitzTorusFamily.natural`. Given a morphism of commutative group
schemes $f:S\to S'$, apply $f$ on geometric points to each cocycle value.
The map commutes with the Galois action by associativity of composition,
so the cocycle equation is preserved. Postcomposition also preserves local
constancy. On the kernel the same level works with cocharacter $f_*y$,
since `cocharacterEvalHom_map` identifies evaluation after postcomposition
with postcomposition after evaluation by naturality of the base change
comparison. The construction uses only the definitions of `IsBasicCocycle`
and `latticeMap` and applies in particular to tori.
