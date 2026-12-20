# Descent of the pinned chart and its subgroups

`finitePinnedChart` proves `FinitePinnedChartStatement`.

Let $L$ be the maximal unramified extension in the separable closure.
Smoothness of the connected reductive generic fibre gives local finite type.
`GaloisPoint.exists_finiteUnramified_definition` applied to the correction in
coefficient points then gives a finite Galois $E/F$ inside $L$. Transport
back to rational points to obtain a `PinnedField`.

For any such field, write $l:G(E)\to G(L)$ for scalar extension. The first
three lemmas use `baseChangeCoeffEquiv` to show that $l$ commutes with
scheme maps and extension from $F$, and intertwines a Galois automorphism
with its lift. In particular $l$ carries the chosen point $t_E$ to $t$.

Over $L$, the pinning identities say $\theta=\operatorname{Int}(t)\circ\delta$,
where $\delta$ induces the action of the rational origin. The integral points
of the base changed model contain $t$ and are stable under $\theta$ by
extension of the integral automorphism. Their pullback to $G(F)$ is $K$
by `integralPoints_eq_comap_baseChangeUnramified`. The Levi image over $L$
contains $t$ by the torus factorization. It is stable under $\delta$, hence
also under $\theta$. Its pullback is the image of $M(F)$ by `range_comap`.
Indeed, the preimage in $M(L)$ of a rational point is Galois fixed by
injectivity of the base changed closed immersion, so descends to $M(F)$.
Taking preimages under $l$ yields both required subgroups of $G(E)$.

Injectivity of $l$ gives the corrected action identity over $E$. Both
$\theta$ and $\delta$ commute with Galois conjugation since they are defined
over $F$. Comparing the identity with its conjugate shows that
$\sigma(t_E)t_E^{-1}$ commutes with every value of $\theta$, hence with all
of $G(E)$. Its $b$-th power is trivial by lifting $\sigma$ to $L$ and using
`ChartOrderBound` and injectivity. The generator has the prescribed finite
order in the cyclic subgroup, giving the remaining component condition.
