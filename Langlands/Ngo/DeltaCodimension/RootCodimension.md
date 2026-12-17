# Codimension and the extra unit for positive defect

`RootCodimensionStatement` gives the admissibility, local closedness,
irreducibility and codimension conclusions used from Theorem 8.2.2(1–2)
of Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
p. 19. For a nonempty stratum, let $\ell$ be the order of $w$, let
$c$ be the codimension of its fixed space on the Cartan, and let $d$
be the discriminant order in the base parameter. The Jacobian order
$e$ satisfies $2e=d+c$. For every $N>2e$ the stratum is realized by
a locally closed irreducible locus at level $N$. Its arc codimension
equals the scheme codimension there and is
$$
\operatorname{linearCost}(\alpha,w,\zeta,m,\ell N)+e .
$$
This combines the constructible jet calculation with closedness in the
exact order locus and independence of level.

`PositiveDefectStatement` is the inequality of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 5.7.1, p. 103,
in scaled coordinates. The numerical hypothesis is
$\sum_i m_i=\ell(2\delta+c)$, the local dimension identity since
$\sum_i m_i=\ell d$. Hence $e=\delta+c$. If $\delta>0$, at least
one root order is positive. The corresponding degree-zero vanishing
condition costs at least one dimension either in the fixed space
defect or in the linear conditions on that space. The arc codimension
is therefore at least $\delta+1$.
