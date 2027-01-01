# Transport of the pinned dual torus to the descent frame

Mœglin and Waldspurger take the twisting class to be trivial and the maximal
endoscopic element to be the pinned dual automorphism in III.6.2, pp. 381–382.
They use this representative for the exceptional auxiliary computation in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

`ParticularDual.TorusStatement` expresses this choice in the coordinates
of a given `DescentGeometry.Alignment`. Fix a particular host, its pinning
$p$, a comparison $C$ at the same triplet, an inner form chart with a
frame and parameter model, geometric root datum $Q$, base and alignment
$e$. In particular $e$ identifies the tori geometrically by conjugation
after the inner identification. Its index map respects the geometric
coroots and twist.

The output `Torus C e` has a matrix twist $N$ on the framed torus $T$.
Its lift is `X.dualTwist`. The embedding $N.j$ is obtained by pulling points
back along `e.torus` and using the original pinned embedding of $C$. Thus
its range is exactly the matrix torus of the original closed representation.
A dual model on the quasi-split chart group has $N.j$ as the embedding for
`T.choice`, keeping the same Galois L-group. The maximal datum and $N$
satisfy `DescentDualDatum.PinnedLift`, including simple connectedness of
the chart group, the embedding condition and preconnectedness of the
whole fixed group.

The matrix roots are exactly the coroots of $Q$. At $i=e.\mathrm{index}(j)$
the coroot of `Q.orbitOf i` on the resolution projects to the transported
coroot of $j$. The original based twist is carried to `Q.σ`. For any
point $z$ of the dual torus and its pullback $s$ to the simply connected
resolution, the value of $s$ on `corootSum` at this root is the value of
$z$ on `Q.twist.Nc i`. Both sums use the individual root period. This
identifies the norm convention for arbitrary points.

At the distinguished datum the left coefficient is one. Every global
equivalence matrix from a datum $D$ to the distinguished datum puts $D$
in `Represents` with both torus points equal to one. This implication
uses the trivial ambient centre in `Comparison`.
