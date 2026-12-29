# Quotient measures at arbitrary real twisted Levi points

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
II.1.2, pp. 185–186, use the neutral algebraic centralizer in the Levi
for the quotient in the equisingular integral. The perturbation construction
in the same section and V.1.3, p. 474, also uses this denominator at the
initial element. The Levi and ambient quotients occur together in the
parabolic calculation of Arthur, *The local behaviour of weighted orbital
integrals*, p. 255, in the derivation of (6.6).

`RealQuotientMeasuresStatement` supplies the measure data for these
quotients. Fix a real parabolic with the specified Levi chart. For every
point $p$ of the real Levi, the full algebraic fixed subgroup of
$\operatorname{Int}(p)\circ\tau$ admits a smooth affine model. For any
such model put $H=Z^\circ(\mathbb R)$, viewed in $M(\mathbb R)$. The
identity component is taken algebraically before taking real points.

Every left Haar measure on $M(\mathbb R)$ or $H$ is right invariant.
Each pair of these measures admits a compatible measure on
$H\backslash M(\mathbb R)$ in the sense of the Weil integration formula.
There are also `RealOrbitMeasures` for this model. These identify $H$
topologically with its closed image in $G(\mathbb R)$ and provide the
compatible ambient quotient measure for any ambient Haar measure and the
pushforward of the chosen Haar measure on $H$.

This is a derived existence result. The fixed Lie algebra has trivial
adjoint determinant on the neutral centralizer, which gives unimodularity
and permits the use of the closed subgroup quotient theorem. Finiteness of
the resulting orbital image on compact sets is a separate question.
