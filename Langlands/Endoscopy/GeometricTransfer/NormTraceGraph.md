# The norm relation in twisted trace coordinates

Consider the geometric correspondence underlying the supports at the start of
Mœglin–Waldspurger, vol. 1, I.5.7, p. 134. `GeometricNorm.graph` consists of
pairs of finite twisted trace tuples obtained from
$\xi(t)e'$ on the endoscopic side and $te$ on the source side, with $t$
ranging over the pinned source torus over the algebraic closure. The first
coordinate is the endoscopic one.

`closed_torus` proves closedness of the orbit of $te$ in characteristic zero
for a twist of finite geometric outer order. The automorphism at $e$ preserves
the pinned torus and the associated negative Borel. Conjugation by the image
of $t$ preserves both subgroups, since the torus inclusion factors through
the Borel. Composing the induced automorphisms on the two subgroups gives
the invariant Borel pair required by `twistedClassZariskiClosed`. The target
identity chart gives the corresponding result at $\xi(t)e'$.

Every related pair lies on the graph by conjugation invariance. Conversely,
`graph_lift` recovers a corresponding point $te$ over a target with closed
orbit by separation of closed orbits. Applying separation on the source too
gives `graph_iff` for two closed orbits when both twists have finite geometric
outer order. `target_iff` specializes this to the rational semisimple target
support over a closed source orbit.

`functional` uses `graph_lift` and uniqueness of the geometric norm class
(`normClass`) to prove uniqueness of the source tuple given the target tuple.
`existsUnique_graph` uses `NormData.target_parameter` for existence at every
rational semisimple target point. No rationality of its source representative
or strong regularity of the target point is required.
