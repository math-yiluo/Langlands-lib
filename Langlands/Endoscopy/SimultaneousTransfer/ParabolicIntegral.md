# Normalized parabolic descent of a twisted orbital integral

## Conventions

Take the measure convention and the regular orbital identity from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 p. 34 and I.3.1 pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the test integral use Waldspurger, *La formule des traces locale tordue*,
§5.4 p. 125, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`, PDF SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
With $j$ the twisted Levi inclusion, the formula is

$$
 f_{\widetilde P}(y)=\delta_{\widetilde P}(y)^{1/2}
 \int_{U\times K}\omega(k) f(k^{-1}j(y)uk)\,du\,dk.
$$

There is a discrepancy with the test formula printed on p. 56, which
uses conjugation by $uk$ and $\omega(k)^{-1}$. For example, in untwisted
$\mathrm{GL}_2$ over a nonarchimedean local field, take the upper triangular
Borel, $K=\mathrm{GL}_2(\mathcal O_F)$, $\omega=1$, $y=1$ and $f=1_K$.
The conjugation integrand is identically one on $U\times K$, of infinite
measure since $U\simeq (F,+)$. The normalized formula above gives a
compactly supported integrand. Its sign for the character agrees with
the weight in [the orbital integral](Centralizer.md).

## Analytic inputs

`ParabolicChart` records the properties used from the twisted spaces
$X,Y$ under $G,M$. There are compatible maps $i:M\to G$ and $j:Y\to X$.
The subgroup $U$ is closed, $K$ is compact and
$(y,u)\mapsto j(y)u$ is a closed embedding. The action of $j(y)$ on $U$
is the restriction of the twisted adjoint automorphism. The positive
locally constant `root` is specified by pushforward of $du$ under this
action, with density $\mathrm{root}(y)^{-2}$. `ParabolicTestStatement`
asks that `constant` give a unique linear map of Schwartz–Bruhat spaces
for a continuous character. The compact $K$ and closed embedding control
the support uniformly in all three variables.

`Iwasawa` requires that $(m,u,k)\mapsto i(m)uk$ push $dm\,du\,dk$ to
$dg$. For subgroups $A,H$ identified by $i$, with the same subgroup
measure through this identification, `quotientMeasure` proves the
corresponding formula on $A\backslash M$ and $H\backslash G$ using
[product integration on left quotients](../../Analysis/Local/QuotientProductPushforward.md)
with scalar one.

## The orbital comparison

Take $p\in Y$, with $A$ fixing $p$ and $H$ fixing $j(p)$. For the
regular comparison these are the neutral centralizers. For every
$y=m^{-1}pm$ in the Levi orbit, `Jacobian` requires equality of the roots
at $y,p$ and the measure identity

$$
 u\longmapsto (\operatorname{Ad}_{j(y)})^{-1}(u^{-1})u,
 \qquad du\longmapsto a^{-1}du
$$

for a common positive $a$. This is exactly the right coordinate in
$u^{-1}j(y)u$. The normalized discriminant scalars must satisfy
$d_G=d_M\,\mathrm{root}(p)\,a$. In the parabolic application one expects
$a=|\det(1-\operatorname{Ad}_{j(p)}^{-1}\mid\mathfrak u)|_F$.
The inputs about the commutator measure and the two discriminants still
require geometric verification.

`ParabolicOrbitStatement` asks for equality of $d_M$ times the Levi
orbital integral of `constant` and $d_G$ times the ambient orbital integral
of $f$. It assumes the ambient integrand is integrable and $\omega$ kills
$U$. The intended cancellation is that the change of unipotent coordinate
contributes $a^{-1}$, leaving precisely the modulus square root. The
weight at $i(m)uk$ splits into the Levi character and the compact factor
in `constant`. If the character is nontrivial on the common stabilizing
subgroup, both forms are zero by definition. Descent to the orbital
quotients also needs separation by ambient-regular evaluations in the Levi.
