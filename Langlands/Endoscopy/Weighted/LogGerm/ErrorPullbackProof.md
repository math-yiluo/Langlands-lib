# Pullback of a power-saving error

`Langlands.Endoscopy.Weighted.LogGerm.errorPullback` proves
[`ErrorPullbackStatement`](../LogGerm.md). For a continuous homomorphism
$\xi$ of split torus point groups, radii $d,d'$ satisfying `IsRadius` and
comparison data `Controls`, a function $f$ satisfying `SavingAt` on the target
with exponent $r>0$ pulls back to one satisfying `SavingAt` with the same $r$.

Fix a source domain parameter $c>0$. By `Controls` there is a $c'>0$ such
that, near one, $\xi$ maps the source domain for $c$ into the target domain
for $c'$. Apply the target estimate at $c'$ to choose $C>0$ and a neighborhood
of one. Continuity and $\xi(1)=1$ pull this neighborhood back to a neighborhood
of one. Intersect it with the neighborhoods for the domain inclusion and the
radius bound $d'(\xi(a))\le Kd(a)$ from `Controls`, where $K>0$.

For each $a$ in this intersection belonging to the source domain,
\[
  \|f(\xi(a))\| \le C d'(\xi(a))^r
    \le C(Kd(a))^r = (C K^r)d(a)^r.
\]
Nonnegativity of the radii lets `Real.rpow_le_rpow` and `Real.mul_rpow`
apply even when a radius vanishes. The constant $C K^r$ is positive.
Both it and the neighborhood may depend on $c$, while $r$ was fixed before
choosing $c$.

The estimate isolates the analytic step in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.4.7(6), p. 308,
with equivalence as in II.3.1, p. 277
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
In the Library's model, applying the estimate to the difference of two
representatives preserves the exponent witnessing `Equivalent` because
pullback commutes with subtraction. The comparison of radii and domains
for a particular geometric map remains a hypothesis.
