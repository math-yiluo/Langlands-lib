# From an inner identification to a geometric inner twist

Let $J,G$ be connected reductive groups over a field $F$ and let $e$ be
an `Elliptic.InnerIdentification` from $J$ to $G$. It is a natural family of
isomorphisms over the cover $\operatorname{Spec}\bar F$, with inner Galois
discrepancies on $\bar F$-points. `GeometricTwistStatement` says that the
isomorphism $e_{\bar F}$ recovered from this family satisfies
`IsInnerGeometric`. In particular, each Galois conjugate agrees with
$e_{\bar F}$ up to inner automorphism as a morphism of group schemes.

Suppose also that $j:P\to J$, $i:I\to G$ and an inner identification
$r:P\to I$ satisfy $i\,r=\operatorname{Int}(g)\,e\,j$ on every test with
a point of the cover, for some $g\in G(\bar F)$. The composites
$e_{\bar F} j_{\bar F}$ and $i_{\bar F} r_{\bar F}$ are then conjugate
over $\bar F$.

This is the change of description needed for the centralizers at a rational
lift in Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§9.6, p. 394. The restriction formula of `CentralizerTwistStatement` gives
exactly the test-wise hypothesis. The geometric conclusion permits use
of maximal tori and the quotient by the coroot lattice.
