# Geometric conjugation of ambient connected centralizers

The common representatives in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, pp. 153–155, use connected centralizers at several
rational twists. The comparison here works over an extension field $K$.
For two `CentralizerPoint`s of the same twisted Levi model, write $x$ and
$x'$ for their Levi coordinates after extension. `CentralizerPoint.Conjugates`
expresses the equation

$$y x = x' \delta_M(y).$$

Thus $y$ sends $x\delta$ to $x'\delta$ by conjugation on the left.
`ambient` maps the equation into the ambient group, using the compatibility
of the twisting automorphisms with the Levi inclusion. `intertwines` turns
this equality into an identity of group scheme maps. It uses base change
of inner automorphisms, naturality of conjugation, and the multiplication
law for inner automorphisms.

`IsConnectedFixed.transport` restricts an intertwining isomorphism to the
connected fixed groups. Each composite with the corresponding inclusion
is fixed, hence lifts through the neutral component by connectedness.
The two lifts are inverse by cancellation of the inclusions. In
`Conjugates.aligned` the neutral fixed groups are those of the two
centralizer points after base change. Cancelling the second inclusion
shows that this restricted isomorphism carries the first embedding of
a common group to the second, provided their composites in the ambient
group are related by conjugation by the image of $y$.
