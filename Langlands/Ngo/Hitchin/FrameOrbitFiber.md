# The orbit map as a fibre of the Picard atlas

This is a point-fibre calculation derived from the change of frame in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.6–4.5.7
(pp. 62–63). Work at a field-valued parameter, with smooth coefficients
and a representation of framed classes by a group $G$. Write $A$ for
the underlying unframed family of the universal framed torsor and $M$
for the group at the mark.

For $i:U\to G$, `orbitFiberIso` represents the fibre of the chart $i^*A$
over $A$ by $U\times M$ with structural map `frameOrbit i`. Over a test
$z:Z\to G$, an element of the fibre consists of $u:Z\to U$ and an
isomorphism from the pullback of $i^*A$ along $u$ to $z^*A$. After the
comparison for iterated pullback, `orbitLabel` reads off the scalar $g$
of this isomorphism. The equation $g\cdot i(u)=z$ makes $(u,g)$ a point
over $G$. Conversely `chartArrows` recovers the isomorphism uniquely
from the equation and the scalar. Naturality follows from compatibility
of the iterated pullback comparison with restriction, and from the
pullback formula for scalars. This retains the entire isomorphism datum
in the fibre, even when there are nontrivial stabilizers.
