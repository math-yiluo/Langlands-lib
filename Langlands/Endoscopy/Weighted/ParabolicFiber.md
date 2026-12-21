# Parabolic descent to corrected orbital integrals

`ParabolicFiberStatement` combines the integration step after (6.2) in
Arthur, *The local behaviour of weighted orbital integrals*, §6,
pp. 250–252, with the change to radical coordinates. The central
parameter is as in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–196. The module states a
conditional reduction and gives no proof.

For an ambient moving orbit $P$, `MovingOrbit.Parabolic` specifies a
Levi orbit $Q$ and compatible `ParabolicMeasures` $D$. The ambient
measure is $D.r.ν$. The character is continuous, trivial on the radical,
and restricts to the Levi character. The ambient test is Schwartz–Bruhat
and the Levi test is `D.compactConstant` for this test, character and a
fixed continuous coefficient $c$ on the compact group. The Levi quotient
has the product coordinates of `MovingOrbit.Cover` for $Q$ and $D.l.ν$.

For $b$ sufficiently near one in general position, the ambient point is
the image of the Levi point. At $x=i(r)nk$ where the conjugated ambient
test is nonzero the weight satisfies

$$
v_{P,b}(x) = v_{Q,b}(r)c(k).
$$

The commutator Jacobian $a$ at the Levi point satisfies
$\delta_P(b)=\delta_Q(b)a$. Thus `ParabolicIntegralStatement` carries
integrability of the ambient integrand to the Levi integrand and gives

$$
\delta_P(b)\int P_b\,d\nu
=\delta_Q(b)\,a\int P_b\,d\nu
=\delta_Q(b)\int Q_b\,d(D.l.ν),
$$

where $P_b,Q_b$ denote the integrands before weighting by $\delta$.
The hypothesis on integrability is eventual in the same filter. Applying
`RadicalFiberStatement` to $Q$ gives the asserted generic equality of
`P.integral` with an element of the complex span of `correctedTerms`.
The existence of the parabolic and radical data is a hypothesis.
