# Approximation by regular pairs in a target chart

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.10, pp. 14–15, lemma (ii), give a closure criterion for
correspondence between semisimple elements. `DiagramApproximationStatement`
is the implication from a diagram to membership in the closure. It allows
any nontrivially normed field of characteristic zero, including the local
fields in the lemma.

Use affine groups locally of finite type over $F$ and a norm chart over
its algebraic closure, with source twist of finite geometric outer order.
The map on centres must be the restriction of the torus map and induce
the specified endoscopic space. Use any twisted space structure on the
fixed points restricting the two geometric actions. Choose a rational
target origin $\delta$ and write the target point as $b\delta$.

If a `SpaceNorm.Diagram` joins $b\delta$ to $p$, then $(b,p)$ belongs to
the closure of

$$
\{(h,g)\in H(F)\times G(F)\mid (h\delta,g)\in D\}.
$$

Here $D$ consists of the rational geometric matches with strongly regular
source. The closure uses the product of the rational point topologies.
The assertion in every left chart expresses the approximation without
choosing a preferred origin for the target. The more general field
hypothesis is motivated by the Zariski density of nonempty analytic
opens in the rational points of a torus.
