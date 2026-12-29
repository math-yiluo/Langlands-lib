# The torus graph of a strongly regular match

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.10, pp. 13–15, compare the tori in a diagram and show that
their map descends for a strongly regular corresponding pair. The following
geometric independence result isolates the argument needed for descent.

Fix a geometric `NormChart` $N$ with Weyl compatibility and simultaneous
conjugators $x,y$ taking the two pinned expressions with common parameter
$t$ to the points $p,\delta$. The convention for the action is
$x^{-1}p\alpha(x)$. Write $i,j$ for the two torus inclusions. Then
`TorusGraph N x y` consists of the pairs
$$
  (x^{-1}i(s)x,\ y^{-1}j(\xi(s))y)
$$
for all $s$ in the source torus. This is the graph of the morphism between
the transported tori on geometric points. Its two projections are the whole
tori since $\xi$ is surjective on points.

`RegularTorusGraphStatement` says that when $p$ is strongly regular this
graph equals `Transfer.CentralizerNorm.Graph`, which allows all parameters
and all simultaneous conjugators for $p,\delta$. In particular the domain
is independent of those choices. The quantifiers cover the entire source
torus, including points outside the stabilizer of $p$. The base field here
is algebraically closed of characteristic zero.
