# Dimension of the twisted test quotient at one parameter

In the interpolation step of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.4.4, p. 976, one needs a
finite-dimensional local quotient. See also vol. 1, I.5.1(1),
pp. 119–120, and II.2.1, pp. 259–260, for geometric distributions and
localization. `Twisted.TwistedDimensionStatement` gives a quantitative
version for the normalized twisted source of `TwistedMap`.

Let $P$ be the invariant parameter in `Coordinates`, with the indicated
Jordan decomposition and orbit representatives, and let $y$ be a point
of its Hausdorff target. The quotient $Q_y$ of orbital classes identifies
two tests when their evaluations agree for regular points with parameter
sufficiently near $y$. The evaluations are the discriminant-normalized
integrals on the neutral centralizer quotient with weight $\omega$ and
the measures of the source. Then $Q_y$ is finite dimensional and

$$
\dim_{\mathbb C} Q_y \leq |R|
$$

for any finite set $R$ meeting every rational twisted orbit in $P^{-1}(y)$.
This includes points with nontrivial unipotent part. A set of semisimple
representatives alone need not meet these orbits. The bound comes from
the character-equivariant test quotient on finitely many orbits as in
`Endoscopy.Weighted.OrbitalGerm.OrbitalSpace.fiberDimension`. It allows
vanishing of contributions due to a stabilizer character.
