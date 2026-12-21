# The conjugate torus of an unramified diagram

In the proof of §5.9(ii), pp. 69–70 of the 15 May 2006 manuscript
of Waldspurger's *L’endoscopie tordue n’est pas si tordue*, the
conjugator $g_0$ yields a torus $T_0$ over $F$. The diagram is used in
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152.
`DiagramConjugateTorusStatement` gives the descent and integral
properties of this torus prior to the construction of its quotient.

Over a characteristic-zero nonarchimedean local field $F$, let $G$ be
connected reductive with reductive model $M$ and $T$ a maximal torus
with an intersected model in $M$. For the lift $\sigma$ of arithmetic
Frobenius supplied by `diagramFrobenius`, suppose that
$g\in M(\mathcal O_{F^{\mathrm{nr}}})$ and $g\sigma(g)^{-1}$ normalizes
$T(F^{\mathrm{sep}})$ inside the geometric group.

The conclusion gives a maximal $F$-torus $S$ split over $F^{\mathrm{nr}}$
and a geometric isomorphism $c:S\to T$ induced by conjugation by $g$.
Thus the image of $S$ is $g^{-1}Tg$. The comparison uses
`GeometricLie.ConjugatesTori` at the level of group schemes.
`IsIntersectedModel` gives a reductive model of $S$ with a closed
immersion into $M$ realizing both the rational and the unramified
integral intersections. For each $F$-automorphism of $G$ restricting
to an $F$-automorphism of $T$ and fixing $g$, one also obtains its
restriction to $S$ over $F$.
