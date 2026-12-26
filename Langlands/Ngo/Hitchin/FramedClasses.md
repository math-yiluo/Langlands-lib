# The commutative group of framed torsor classes

For an affine, flat, locally finitely presented commutative group scheme
$H$ over $S$ and any $Z\to S$, `FramedTorsor.classesGroup` gives a
commutative group structure on `Classes H Z`. These are isomorphism classes
of fppf $H$-torsors on $S$ with a section over $Z$. The isomorphisms
must respect the chosen section. For the marked curve one takes the group
$J_a$ on the curve and the morphism given by the mark. This is the group
law on classes underlying the rigidification of Ngô, *Le lemme fondamental
pour les algèbres de Lie* (2010), §4.5.6 and Proposition 4.5.7, pp. 62–63.

Multiplication sends two frames to their image in a contracted product.
The induced map on products of torsors takes the product frame to the
product frame. This gives descent to classes, and `cls_product` identifies
multiplication with the class obtained from any choice of contracted
product. Associativity and commutativity follow by applying the torsor
associator and braiding to the specified frames.

The trivial torsor framed by the identity gives the unit. Its unit
comparison carries a frame to the product with the identity frame.
For the inverse, retain the section and invert the action on the torsor.
The difference pairing identifies $P^{-1}\times^H P$ with the trivial
torsor, sending the pair of identical sections to the identity. This proves the
inverse law and `cls_opposite`. No uniqueness of framed arrows or
representability assumption enters the construction.
