# Rational Jordan factors in a pinned chart

This is the group part of the compact decomposition in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.2, p. 142, together
with a support calculation for §4.4, pp. 144–145. The result works in
one fixed chart throughout, including for subgroups. The definition of
compactness in the paper depends on that choice.

Let $E/F$ be a finite Galois extension of nonarchimedean local fields,
with extending valuation and the module topology, and put $p$ equal to
the residue characteristic. Use an affine group $G$ locally of finite
type over $F$ and a discrete group acting by continuous automorphisms
on $G_E(E)$. Use `IsPinnedChart` with origin $o$, correction $t$, component
$\theta$ and bounds $a,b$. In particular these bounds are prime to $p$.
Write $e$ for extension of points, $c$ for the inverse of the chart at
$o$, and $j(\delta)=(e(c(\delta))t^{-1},\theta)$ in the semidirect product.

* If the cyclic subgroup of $j(\delta)$ has compact closure, there is
  a unique $\delta=u\eta$ with $u\in G(F)$ topologically unipotent,
  $j(\eta)$ of finite order prime to $p$ and $u\eta=\eta u$. The factors
  transform by simultaneous conjugation. The centralizer of $\delta$ is
  the intersection of the two centralizers on rational points.
* `HasChartSubgroup` means that a subgroup of $G_E(E)$ containing $t$
  and preserved by the action of $\theta$ pulls back to the given subgroup
  $K$ of $G(F)$. For any such closed $K$, if $c(\delta)\in K$, then
  $u,c(\eta)\in K$. This is the restriction criterion for a Levi in
  common coordinates.
* For a twisted unit with origin $o$ and subgroup $K$ satisfying
  `HasChartSubgroup`, every member $\delta$ is compact in this chart,
  $u\in K$, and $\eta$ belongs to the unit.
* For any twisted unit containing $\eta$, the conjugate $x^{-1}\delta x$
  belongs to the unit exactly when $x^{-1}\operatorname{ad}(\eta)(x)$
  and $x^{-1}ux$ both belong to its subgroup. On the centralizer of
  $\eta$ the unit test is the indicator of the subgroup at $x^{-1}ux$.

The subgroup criterion comes from the power $ab$ in `TwistedPowerStatement`.
The compactness and topological hypotheses used for this formulation
are those of `ChartTopologyStatement`. This statement leaves the choice
of pinned data and verification of the subgroup criterion to applications.
It precedes the passage from $u$ to the Lie algebra.
