# Containment of bad places under endoscopy

`System.Parameters.parameterPlaces` proves `ParameterPlacesStatement`.
Let $\mathcal X'$ be an endoscopic parameter with image $\mathcal X$.
Assume `RootComparison` and that $\mathcal X$ satisfies `Outside.Good`.
Then $\mathcal X'$ satisfies `Outside.Good` as well. With the ramified
places already in $V$, this is the implication
$S(\mathcal X)\subseteq V \Rightarrow S(\mathcal X')\subseteq V$.
It concerns (nr1) and (nr2) only. The level conditions (nr3) and (nr4)
play no role.

Fix a finite place $v$ outside $V$ and any root value $z$ of $\mathcal X'$
at $v$. The hypothesis `RootComparison` gives a root value $w$ of
$\mathcal X$ at the same place. It also says that the endoscopic root has
type one, so the only tests on $z$ are that it is a unit and that $z-1$
is a unit when $z\ne 1$.

`GoodRoot.of_norm` transfers these tests from $w$. If $z=w$, both tests
follow directly. In the doubled norm case $z=w^2$, the comparison
requires that $w$ be subject to both sign tests. By multiplicativity of
the valuation (`LocalUnit.mul`), $w^2$ is a unit. When $w^2\ne 1$, we
have $w\ne 1$ and $w\ne -1$. Thus (nr2) makes both $w-1$ and $w+1$
units. Applying `LocalUnit.mul` again shows that
$w^2-1=(w-1)(w+1)$ is a unit. Applying this argument to every such
$v$ and $z$ proves the result.

The tests are those of C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.6,
pp. 760–761. The root comparison comes from the proof of VII.1.7(3),
p. 765. VII.1.9, p. 767, defines $S(\mathcal X)$, and VII.3.3, p. 790,
uses the containment after the main theorem.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
