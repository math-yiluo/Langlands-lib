# Change of twisting character on elliptic lifts

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, IV.1.6, p. 438, first considers the case
$\omega(g)=\mu(g)/\mu(\theta g)$. In the chart with origin $\gamma_0$,
the factor $\mu(g)$ at $g\gamma_0$ changes an $\omega$-representation
into a representation for the trivial twisting character. In the unitary
case this is the multiplier `Multiplier.untwist`. The elliptic triples,
imaginary twists and zero normalization are described in IV.1.2, p. 429.

`EllipticMultiplierStatement` states the corresponding change at the
level of the lifted data of `EllipticParameter`. It allows two twisting
characters $\omega,\omega'$ and any multiplier $C$ of modulus one between
them, with group character $\chi$. On a lift with point $\delta$, the
Levi action is multiplied by $\chi|_M$ and the operator by $C(\delta)$.
`Multiplier.reverse` uses the reciprocal character and reciprocal factor.
The two changes are inverse on lifts, preserve `IsElliptic` in both
directions and commute with all imaginary height twists. In particular
the assertion concerns the full commutant condition in `IsElliptic`,
as well as the inducing representation.

On the fixed split subgroup the inducing character is multiplied by
the restriction of $\chi$. The statement includes preservation of
`IsEllipticZero` when that restriction is trivial. It makes no choice of
new zero representative for a general character. The assertions here
concern the parameter change alone. The topological comparison of
Paley–Wiener spaces in IV.1.6 also requires control of the estimates.
