# Framed torsors under change of parameter

The rigidification of Ngô Bảo Châu, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §§4.5.6–7, pp. 62–63,
requires both restriction in the parameter and multiplication of
framed torsors. This file treats an arbitrary group scheme $G$ over
$S$ and a mark $A\to U$ on a test scheme $U$ over $S$.

`FramedTorsor.Fiber G U A` uses the pullback group on $U$. For a map
$U\to V$ over $S$ and a compatible map $A\to B$ of the marks,
`restrictObj` restricts the torsor by `FppfTorsor.reindex` and lifts
the original framing composed with $A\to B$ through the pullback. The
projection of this lift is the given composite. This formula and
injectivity of the adjunction on points give the functor `restrict` on
framed groupoids. The same argument proves that the torsor comparison
maps preserve the frames in `restrictId` and `restrictComp`.

For a commutative group, `product` equips a given contracted product
with the image of the pair of frames. `productMap` and `productSymm`
lift the induced maps and symmetry of contracted products by evaluating
their formulas on this pair. In particular the framed isomorphism class
of the product is independent of the chosen product presentation, by
applying `productMap` to the two identity maps. The construction takes
the contracted product as input.
