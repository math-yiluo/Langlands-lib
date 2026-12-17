# Two-sided trace products on a similitude slice

`similitudeConjugation` is the algebra automorphism $x\mapsto gxg^{-1}$
for a similitude with underlying unit $g$. Its compatibility with the
involution follows from $g\tau(g)=c$ and centrality of the multiplier
$c$. On the group of similitudes the induced map is conjugation, since
conjugation fixes the multiplier.

Let $B$ be a finite-dimensional simple rational algebra with involution
$\sigma$. The real slice Haar measure of trace density one is invariant
under conjugation by real slice points. Indeed, `HasSliceTraceDensity.map_of_algEquiv`
preserves the density and `HasSliceTraceDensity.haar_eq` gives uniqueness.
For a full order in $B$, finite congruence volume independence applied
with the same order in both arguments gives finite trace compatibility of a finite
adelic Haar measure with itself. By `AreFiniteCongruenceTraceCompatible.eq_map`
this measure is invariant under the inverse of every conjugation by a
finite adelic similitude. In each case, left invariance and invariance
under $x\mapsto g^{-1}xg$ imply right invariance.

`exists_sliceTraceQuotient` takes a full order and any such finite Haar
measure. It forms the product with the real trace measure and transports
right invariance to the slice. Discreteness of the rational slice subgroup
and `compatibleMeasureExists_counting` give a quotient measure compatible
with the product and counting measure. No finiteness of the quotient mass
is required.
