# Matching finite plane parameters outside the level primes

For the completed order $O$ and the projector $p$ on the primes dividing
$n$, `HasPlaneLevelMatch θ Λ n b d` asks for a finite adelic unit $t$.
Both $t$ and $t^{-1}$ must be one modulo $nO$, and the difference
$\theta(t)bt-d$ must be supported on $p$. Here rational parameters are
included in the finite adelic algebra and the involution is extended to it.

`exists_planeLevelMatch` proves this condition on all nonzero multiples
of a single positive integer, for symmetric units $b,d$ in a finite
simple rational algebra with second-kind involution and stable order.
Twist the involution by $b$. The new involution $\theta_b$ fixes $b^{-1}d$
and is still of the second kind. By `exists_integralFrameFactor` there is
a finite set of places outside which one can factor $b^{-1}d$ as
$\theta_b(w)w$, with $w$ and its inverse integral. Take the modulus to be
four times the product of the corresponding primes. On a multiple $n$
use the factorization off the primes dividing $n$. Multiplying by $b$
gives $\theta(w)bw=d$ there by `IsFrameAdjoint.baseChange`.

Use `framePatchUnit` to replace $w$ with one on $p$. Its projection off
$p$ is unchanged. The deviations from one of the patched unit and inverse
belong to $nO$ by `complement_smul_planeLevel`.

For integral plane parameters of two rational levels,
`IsNormalizedPlaneFamily.orbit_mass_eq_of_match` now gives equal orbit
masses whenever the matching condition holds, $4\mid n$, $n\ne 0$ and the
second orbit is measurable. This applies `planeLevel_pivot` and the
transport comparison in `HermitianPlaneWeights` to the completed order.
