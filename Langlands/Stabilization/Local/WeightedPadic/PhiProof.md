# Gluing the p-adic weighted character map

`weightedCharacterPhiStatement` proves `WeightedCharacterPhiStatement` of
[Phi](Phi.md). It constructs the unique complex linear map
$\Phi:C.\mathrm{ac}\to O.\mathrm{almost}.Q$ satisfying
\[
  I_i(X,\Phi f)=J_i(X,f)
\]
for all $i$ and all Levi heights $X$. Here $I_i$ is the trace coefficient
on the compact component at $X$, and $J_i$ is the weighted coefficient
on the compact slice at the ambient height $p(X)$. We use the same symbols
for the coefficients on compact classes and compact tests.

This is the nonarchimedean gluing argument of J.-L. Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §6.4,
pp. 132–137, especially the proposition on p. 134 and (9)–(10) on
pp. 136–137 (`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
The five hypotheses in `Phi` supply the spectral input. In particular,
`LocalizedRealization` supplies the conclusion of the Paley–Wiener
argument with the uniform level of p. 135. We write $b$ for the factor
multiplying the coefficient in (9), denoted $\bar b$ there.

## From trace separation to separation at one height

`coefficient_linear` applies to either family of linear forms. For each
fixed argument the function of the imaginary parameter is continuous
by `TraceSeparates` or `WeightedContinuous`. Its product with
$\operatorname{phase}(-X)$ is continuous on the compact torus of the
full lattice, hence integrable against the Haar probability measure.
This justifies addition under the integral. A scalar also passes through
the integral. Composing the forms with the component or slice map gives
`almostTrace_linear` and `almostWeighted_linear`.

Suppose two compact classes have all their trace coefficients equal.
By linearity each trace of their difference has all coefficients zero.
`eq_zero_of_heightCoefficient_eq_zero` chooses a lattice basis and
transports the trace to a product of circles using `TorusCoordinates` in
`Schwartz.FourierSeriesProof`. The image measure is finite and positive
on nonempty open sets because the coordinate map is a homeomorphism and
the original measure is Haar probability. The character indexed by $m$
on this product corresponds to the height coefficient at the lattice
vector with coordinates $-m$ by `torusCoefficient_eq`. Thus
`eq_zero_of_torusFourierCoeff_eq_zero` gives vanishing of the continuous
trace everywhere. `compact_ext` now uses the separation clause of
`TraceSeparates` to identify the two classes.

For an almost compact class $x$, write $x_X$ for `O.component X x`.
The slice representing $x_X$ is fixed by the cutoff at $X$. Applying
`TraceSupport` to this cutoff proves `trace_component`,
\[
  I_i(Y,x_X)=1_{\{X\}}(Y) I_i(Y,x).
\]
Consequently equality of all $I_i(X,\cdot)$ at the single height
$X=h_j=O.\mathrm{ht}(j)$ implies equality of the compact components
there. By `OrbitalChart.eval_component` these components give the
original orbital values at $j$. This proves `eval_eq_of_trace_eq`.
Varying $j$ and using `orbitalQuotient` yields `almost_ext`, the
separation used in §6.4 (5).

## Representatives at one level

`realize_at_level` fixes an input compact open subgroup $K$. Intersect
it with the open kernel of the linear part of the ambient height. Every
slice $f_a$ of every $K$-bi-invariant $f$ is bi-invariant under this
intersection, since both translations preserve the height. Apply
`LocalizedRealization` at this smaller level to obtain one compact
open subgroup $L$ of the Levi. For each $X$ use $f_{p(X)}$ and the
singleton multiplier $1_{\{X\}}$ to choose an $L$-bi-invariant compact
test $F_X$ satisfying
\[
  I_i(Y,[F_X])=J_i(Y,f_{p(X)})1_{\{X\}}(Y).
\]

The singleton multipliers play the role of the partition of unity on
p. 136. `HeightChart.glue` gives an almost compact test $g$ with slice
$1_{\{X\}}(H_M)F_X$ at $X$. In particular $g(m)=F_{H_M(m)}(m)$,
where $H_M$ is the Levi chart height. Intersecting $L$ with the open
kernel of its linear part preserves both this index and the value of the
test under left and right translations. Both intersections are compact
open since open subgroups are closed. The resulting level depends only
on $K$. By `TraceSupport` at $Y=X$ the slice of $g$ gives exactly the
required coefficient $J_i(X,f)$.

`existsUnique_represents` chooses one such class for each $f$. The two
coefficient linearity lemmas and `almost_ext` force additivity and
homogeneity of the chosen classes. The same separation identifies any
other representing map pointwise. It also identifies the class of each
representative constructed at the specified level with the value of the
selected map, independently of the choices used to define that map.

## Multipliers, localizations and cutoffs

* For (10), multiplying $f$ by $b$ of the ambient height replaces the
  slice at $a$ by $b(a)f_a$ by `HeightChart.cut_point`. At $X=h_j$ the
  trace coefficients of the new output therefore agree with those of
  $b(p(h_j))\Phi f$. Apply `eval_eq_of_trace_eq` at $j$.
* For (9), include a compact localization $\varphi$ in the almost compact
  quotient using `O.ofCompact`, which preserves orbital evaluations.
  At $X=h_j$, `TraceSupport` removes the Levi singleton cutoff and
  `WeightedSupport` removes the ambient singleton cutoff at $p(X)$.
  The assumed coefficient identity for $\varphi$ now gives the same
  traces at $X$ as $b(X)\Phi(\mathrm{includeTest}\,f)$. Again compare
  evaluations at $j$. This comparison needs only the coefficient identity,
  so it applies even if $b$ has infinite support.
* `compactCut_eq_slice` shows that a compact cutoff with multiplier one
  at $a$ has the original slice at $a$. For orbital forms use $a=h_j$
  and `OrbitalChart.atHeight`. For weighted coefficients use $a=p(X)$
  and `WeightedSupport`. Each value thus agrees with its definition on
  almost compact tests and is independent of the chosen cutoff.
