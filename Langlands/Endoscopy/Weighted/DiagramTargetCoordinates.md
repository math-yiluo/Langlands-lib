# Character coordinates on the quotient torus

The diagram in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.1.7(1), pp. 10–11 and II.4.4–8, pp. 303–309 relates a
twisted torus and a first endoscopic torus. This module gives an integral
comparison of the cocharacter description `DiagramTorusQuotient` with the
character description `TwistedTransferFactor.InvariantLatticeMap`. It is
derived from the two descriptions and the perfect root datum pairings.

## Integral descent

Write $\pi:Y\to Y'$ for the surjection on cocharacters and $t$ for the
left action of the twist on $Y$. Its transpose `pull` on characters is
injective. Indeed `back` composed with `pull` is multiplication by the
positive period on the torsion-free character lattice.

`exists_pull_iff` says that the image of `pull` is exactly the group of
invariant characters. One inclusion follows from $\pi t=\pi$. Conversely,
if $x$ is invariant and $z$ is in the kernel of $\pi$, there exist $m>0$
and $v$ with $mz=v-tv$. Then $m\langle x,z\rangle=0$, so the integral
pairing with $z$ is zero. Thus the functional of $x$ descends along $\pi$.
The target perfect pairing realizes the descended functional as a character.
This argument allows torsion in the quotient of $Y$ by $(1-t)Y$.

## Coordinates

Let $u$ identify source characters with the characters of a torus $S$,
intertwining the action on weights with pullback by the inverse torus
automorphism. Suppose $f:X^*(U)\to X^*(S)$ identifies the target torus
characters with the invariants, as in `PinningClasses.PinnedLevi.invariants`.
Invariance under an automorphism is equivalent to invariance under its
inverse. Thus $u\circ\mathrm{pull}$ and $f$ are injective with the same
image. `targetCoordinates` is the resulting additive equivalence $u'$ to
$X^*(U)$. The formula $f(u'(x))=u(\mathrm{pull}(x))$ holds for every
character and characterizes $u'$ uniquely.

For a pinned cover, `DiagramCoverTori.pull_of_torus` also computes `pull`
when a ground-field morphism of tori induces the projection in the given
root datum coordinates. Pair with an arbitrary source cocharacter and use
associativity of composition of the three morphisms. The result is ordinary
pullback along the base-changed morphism followed by the weight equivalence.
The coordinate construction does not require this additional realization.
