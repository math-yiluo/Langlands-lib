# Schwartz densities from orbital height fibres

In the proof of Lemma 4.3 of *A stable trace formula III*, §4,
pp. 54–60, Arthur separates the place carrying the correction from
the other places. `OrbitalFibre` gives a sufficient criterion for the
Schwartz density in this argument, conditional on a decomposition into
the following local data.

Let $x$ be an almost compact orbital class, $T$ a linear functional on
compact orbital classes and $\Lambda$ a discrete height subgroup in a
finite-dimensional real normed space. Write $x_z$ for the height slice.
Given a continuous linear map $P$ on the ambient height space and the
profile $b$ of a `HeightFibre` for the other places, `value` is
$$
  w\longmapsto\sum_{z\in\Lambda} T(x_z)b(w-Pz).
$$
`schwartz` applies `HeightFibre.exceptional` when $T(x_z)$ decreases
rapidly. `of_cuspidal` gives one way to verify this hypothesis. It uses
geometric cuspidality, locally constant height on the class parameters,
a compact class minus a Schwartz correction, and membership of $T$ in
the span of the specified functionals modulo the annihilator of the
induced kernel.

For each $i$ let $F_i$ be a finite sum of these functions evaluated at
$u y$ for a linear isometry $u$ from the parameter space $Y$.
`profile_schwartz` uses the antilipschitz property of $u$ to restrict
the Schwartz sum. With a second finite sum weighted by $a_i$, `density`
constructs the Schwartz function
$$
 d(\xi)=\int_Y e^{2\pi i\langle y,\xi\rangle}\sum_i a_i F_i(y)\,dy .
$$
For a bounded test $g$ as in `BoundedTest`, let $\beta$ be its
restriction along the Levi family. The inverse Fourier pairing
`integral_heightDensity` and `LeviFamily.atZero_eq` give
$$
 \sum_i a_i\int_Y F_i(-y)\widehat\beta(y)\,dy
 =\int_Y d(\xi)\beta(\xi)\,d\xi .
$$
For nontrivial $Y$, `mem_leviForms` applies `leviForms.integral` and
congruence on these tests. Identifying a particular distribution with
the left side requires its height expansion.
