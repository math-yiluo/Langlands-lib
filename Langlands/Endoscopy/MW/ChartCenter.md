# Fixed dual centers in the chart of a triplet

`Langlands.Endoscopy.MW.ChartCenterStatement` gives the torus coordinates
for the center comparisons of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.2, p. 58, (1)–(2) and I.3.3,
pp. 60–61, (2).

Work in a `MatrixChart` of a triplet over a field of characteristic zero.
Let $x$ be a dominant character fixed by the Weil action and the inverse
based twist. Suppose a `DualSubgroup` contains the Weil section and has
the associated dual cocharacter as a `DefiningCocharacter`. In particular
its kernel $\widehat M$ is the full commutant in the ambient dual of this
cocharacter.

The image $\Gamma$ of the Weil action on the based datum is finite.
The standard Levi $S$ has simple roots those $\alpha$ for which
$\langle x,\alpha^\vee\rangle=0$, with the inclusion of $\Gamma$ as
action. The inverse based twist gives a `LeviTwist` on $S$.
The chart's torus map and the projection onto $\Gamma$ give a
`LeviCenterChart`, so the annihilator of the indicated simple coroots
maps onto the full center of $\widehat M$ and the action agrees with
conjugation by lifts of Weil elements.

The torus map restricts to an isomorphism from `S.fixed` to the
Weil-fixed matrix center. Under this isomorphism the action of the
`LeviTwist` is conjugation by the chart's twist matrix. The kernel of
the difference map corresponds to the joint fixed center. Within the
Weil-fixed part, membership in the pinned fixed ambient center is
equivalent to centrality in the ambient dual group.
