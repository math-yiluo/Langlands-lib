# Points and geometric identifications of K-Levi spaces

The construction of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume 1, I.3.5, pp. 63–65, restricts corrected
geometric identifications to the components of a real Levi space. This
module gives the coordinate form of the restriction step in the proof of
(1) on p. 64.

`KLeviSpace.points` is the disjoint union of the real points of the
retained components. In the left coordinates of `LeviSpace`, write $m_i$
for the group inclusion and $z_i$ for the origin of the twisted Levi.
Then `embed` sends $(i,x)$ to $(i,m_i(x)z_i)$ with the same ambient index.
`KLeviCoordsStatement` states that it is injective, its image is the
simultaneous twisted normalizer on exactly those components, and each
inclusion intertwines twisted conjugation. The convention for `conj` is
$x\mapsto g^{-1}x\theta(g)$.

Given any correction $g$ carrying the parabolic pair on $j$ to the one on
$i$, `Restricts` specifies the induced geometric group isomorphism $e$
and the shift $s$ of the Levi space map. On every geometric test, the
inclusions intertwine $e$ with the corrected group map and $x\mapsto e(x)s$
with the corrected space map. The shift intertwines the Levi twists.
The statement gives existence and uniqueness for each such $g$. It does
not assert a choice of corrections with simply connected descent data.
