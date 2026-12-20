# Central translation on stable semisimple classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.4, pp. 81–83, give the closure criterion (st4) for stable
conjugacy. The translations in II.4.8, p. 309, act on stable distributions.
This module constructs the corresponding motion of classes and the
permutation on stable orbital integrals in a quotient presentation.

## From regular pairs to semisimple classes

Write $X$ for the rational twisted space and $\iota:X\to Y$ for the map
to geometric points. In `StableProjection` the class map $\pi$ on the
semisimple locus $S$ is assumed to be a topological quotient onto $C$.
Write $U\subseteq S$ for the strongly regular locus. For $x,y\in S$ the
presentation requires $\pi(x)=\pi(y)$ exactly when $(x,y)$ belongs to
$$
\overline{\{(u,v)\in U\times U\mid
  \iota(u)\text{ and }\iota(v)\text{ are geometrically conjugate}\}}
$$
in $X\times X$. The closure condition is the source criterion. The
quotient topology is an explicit hypothesis on the chosen model of $C$.

`CentralMotion` supplies a family $z:R\to G$ of central translations
through a continuous homomorphism, a central geometric realization
compatible with $\iota$, a topological twisted space, and preservation of
$S$ and $U$. Translation by $z(t)$ preserves and reflects geometric
conjugacy because the geometric translate commutes with conjugation and
is invertible. The map on pairs is continuous, so it preserves the
closure above. Consequently the definition
$$
\sigma_t(\pi(x))=\pi(z(t)x)
$$
is independent of the chosen representative. `σ_apply` gives this formula
for every $x\in S$. Surjectivity yields the action laws `σ_one` and
`σ_mul`.

For fixed $t$, `continuous` descends continuity along $\pi$. For fixed
$c$, use a single representative to obtain continuity in $t$. In
particular `tendsto` gives $\sigma_t(c)\to c$ as $t\to 1$. With a locally
compact parameter group `continuous_action` gives joint continuity by
Mathlib's `Topology.IsQuotientMap.continuous_lift_prod_right`.

## Index labels and Haar measures

`classes` applies to any translated index family with the given point
motion and class labels. To construct such a family, `Presentation`
uses a `Stable` realization from `OrbitalPullback`. Its points enumerate
$U$, its labels come from $\pi$, and its rational orbit representatives
cover the regular points in each geometric class. `covers` applies
`Covers.of_loci` to the two geometric classes. Preservation of $U$ for
$t$ and $t^{-1}$ provides coverage in both directions.

With preservation of the raw test space and `Orbit.Transport` for each
corresponding pair of rational representatives, `translations` applies
`Stable.translation` and `classes`. It gives the pullback on tests, the
point permutation with factor one, and the action $\sigma_t$ on labels.
The measure transport includes equality of scalar normalizations. The
result concerns the full regular locus. A smaller locus used for matching
requires a separate check that the point translation preserves it.

Finally `Chart.commute` compares the two orders of pullback along a
central translation and any other left translation preserving the same
chart. This gives the commutation on raw tests used for auxiliary central
averages.
