# Support on the fibres of the height projection

`FibreSupportStatement` isolates the compactness argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.4.2, p. 1184, including the restriction to a fixed ambient height used
on p. 1185. In the notation of `LeviTriangle`, let $E=\mathcal A_R$,
$V_i=\mathcal A_R^i$, and write $P_i$ for orthogonal projection onto
$V_i^\perp$. The relative spaces preserve joins. On the fibre through $X$
of $P_m$, `fibreHeight V m l X` sends $z\in V_m$ to $P_l(X+z)$.

For $d_R^g(m,l)\ne 0$ this is a closed embedding. Its image projects to
the single point $P_g X$ under $P_g$. Parametrize the fibre directions
by any closed embedding $\iota:Y\to V_m$. For the real height space use
the identity, and for a lattice of directions use its inclusion. Suppose
that a coefficient $f(y)$ can be nonzero only when $P_l(X+\iota(y))$ belongs
to a set $S$ whose slice at $P_g X$ is compact. For instance, $S$ may be a
compact set of heights supporting the constant term, or a set with compact
slices for almost compact input.

Then $f$ has compact support. If continuous it is integrable against any
locally finite Borel measure. If $Y$ is discrete, $f$ is integrable for
counting measure and its integral equals the finite sum over its exact
support. The result supplies the integrability needed in
`InvariantDescentStatement` when the support and regularity hypotheses hold
for each relevant coefficient. The implication from support of test
functions to support of their character evaluations is an input here.
