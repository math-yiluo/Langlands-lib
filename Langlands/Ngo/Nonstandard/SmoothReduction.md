# Matched volumes and reduction of smooth models

This is a local calculation for the measures preceding Theorem 1.12.7 and
the connected model volume in Corollary 8.2.10 of Ngô, *Le lemme fondamental
pour les algèbres de Lie*. It gives a criterion for comparing two such
volumes if smooth models and compatible maps on their congruence subgroups
are available.

Let $M,N$ be integral models of commutative affine groups locally of finite
type over a nonarchimedean local field $F$. Write $U,V$ for their integral
subgroups and $U_1,V_1$ for the first congruence subgroups. For a morphism
of generic fibres with map $f$ on rational points, `CongruenceComparison`
specifies a homomorphism $g$ in the opposite direction and an integer
$n$ prime to the residue characteristic. It requires $f(U_1)\subset V_1$,
$g(V_1)\subset U_1$, and the two composites on those subgroups to be the
$n$th power maps. The definition does not require $f(U)=V$.

`bijOn` uses the pro-$p$ property and `proPPower`. Injectivity of the
power on $U_1$ yields injectivity of $f$ there. For $y\in V_1$ take an
$n$th root $z\in V_1$. Then $g(z)$ is a preimage in $U_1$. As the two
subgroups are compact open and $f$ is continuous, `MatchesHaar.image_eq`
gives $dt(U_1)=du(V_1)$ for measures matched by $f$.

For smooth $M$, `volume_smooth_integralPoints` uses the Henselian property
of the valuation ring and `IntegralModel.relIndex_congruenceSubgroupAt_one`.
The index of $U_1$ in $U$ equals the order of the special fibre over the
residue field. Multiplying by the congruence volume gives
$$
dt(U)=\# M_{\mathrm{sp}}(k)\,dt(U_1).
$$
Applying this to both models and cancelling the common finite positive
volume proves `CongruenceComparison.volume_eq_iff`. Equality of integral
volumes is equivalent to equality of the two special fibre orders. The
construction of the models and comparison of these finite orders are
separate geometric questions.
