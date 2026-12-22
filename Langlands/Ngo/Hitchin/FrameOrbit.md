# The open orbit from relative frames

The product construction of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.15, p. 84, uses the action of centralizer torsors on the
complement of the marked points. This module derives the orbit data
used in the arrow calculation from the classification by relative frames.

Take restriction functors $r$ to pairs and $j$ to torsors for a
commutative affine flat locally finitely presented group $H$, and an
affine structure group for the pairs. Fix a reference $P$ with a
`RegularAction` on $r(P)$. Assume every pair on the open is locally
related to $r(P)$, meaning that their two bundles admit local points
with equal fields. Let $I$ have a chosen section of $j(I)$, and let
$F_R$ be global autoequivalences with a `NaturalTranslation` on
restriction by each $j(R)$.

`DiscProduct.RegularAction.frameOrbit` takes as orbit functor the inverse
of the equivalence $d$ sending a pair to its relative frame torsor.
It transports left tensoring by $j(R)$ through $d$ to obtain the open
autoequivalence. The unit of $d$ followed by the inverse comparison
on frames identifies restriction of $F_R$ with this autoequivalence
after restriction. The identity frame points $d(r(P))$. Braiding and
the left unit map remove that pointed factor on the right, giving the
orbit identification at $P$. Applying this identification in reverse for
$I$ and then removing $j(I)$ by its section identifies the orbit of
$j(I)$ with $r(P)$. Full faithfulness and `frameOrbit_essSurj` follow
from the equivalence. No extension of open torsors to global ones is
asserted here.
