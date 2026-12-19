# Integrability of character-weighted restrictions to proper orbits

`weightedIntegrable` proves [WeightedIntegrableStatement](OrbitRestriction.md).
Let $A$ be a second countable locally compact Hausdorff group with its
Borel measurable structure, and let $X$ be a Hausdorff twisted space for $A$.
Let $H$ be a closed subgroup of the stabilizer of $p\in X$. Assume the orbit map
$\pi:H\backslash A\to X$, $Hx\mapsto x^{-1}px$, is proper. For every
Schwartz–Bruhat test $f$ on $X$ and continuous complex character $\omega$
of $A$, the [weighted restriction](Centralizer.md) is integrable for the
compatible quotient measure supplied by `OrbitMeasure`.

This is the convergence step for the source integral in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, p. 34
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
There $H=G_\gamma(F)$ and $p=\gamma$. The discriminant factor is outside
the integral. Properness is a hypothesis of this analytic result.

## Proof

If $\omega$ is nontrivial on $H$, `weightedOrbit` is the zero function,
which is integrable. Otherwise, writing $q(x)=Hx$, the pullback of the
restriction along $q$ is
$$
x\longmapsto \omega(x) f(\pi(q(x))).
$$
This formula on representatives gives both hypotheses of
[the proper map criterion](OrbitIntegrable.md) `orbitIntegrable`.

* The quotient projection $q$ is continuous, and properness gives continuity
  of $\pi$. The test is continuous by local constancy, so the displayed
  function is continuous by continuity of $\omega$ and multiplication.
* Take $K$ to be the closure of $\{y\mid f(y)\ne 0\}$, compact by the
  definition of a Schwartz–Bruhat test. For each coset choose a representative
  $x$. A nonzero product forces $f(\pi(Hx))\ne 0$, so $\pi(Hx)\in K$.

Thus the restriction is continuous on the quotient and has support in the
compact set $\pi^{-1}(K)$. The criterion gives integrability without any
unitarity assumption on $\omega$.
