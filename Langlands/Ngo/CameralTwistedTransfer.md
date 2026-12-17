# Transfer of cameral group schemes

`CameralTwistedTransferStatement` formulates the construction of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 2.5.1,
pp. 37–38, for a root subdatum $H\subset G$ on common lattices. Both
data are reduced with finite root sets and finite free lattices, and the
field satisfies `GoodCharacteristic` for each chosen base. Over a scheme
$S$ over the field, assume a map $\nu:\mathfrak c_H\to\mathfrak c_G$
of twisted quotients satisfying `IsFramedTransfer` in a common torsor.

Let $M$ and $N$ be group schemes on the two quotients with evaluations
representing the fixed functors for $G$ and $H$, respectively. Alternatively,
let both represent the subfunctors defined by the geometric root conditions.
These two cases correspond to the two homomorphisms in the proof of
Proposition 2.5.1. The root case can use any realization with its comparison
evaluation, including a regular centralizer identified with the root model.

`HasTransfer` asks for a group scheme homomorphism $m:\nu^*M\to N$.
`MatchesTransfer` requires equality of its value at a framed lift and the
original section's value at the corresponding ambient lift. This is the
pointwise prescription of `transferFamilies` and `transferRootFamilies`.
It is imposed on all tests, even over the discriminant, and is required
to determine $m$ uniquely. In addition, the pullback of $m$ along every
$c:Y\to\mathfrak c_H$ with $\nu c$ in the regular semisimple open of
$G$ must be an isomorphism. This file states the result.
