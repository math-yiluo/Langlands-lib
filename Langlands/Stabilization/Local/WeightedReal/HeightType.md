# Entire extension from projected height support

`HeightTypeStatement` isolates the support and exponential type argument for
(1) in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.1.2, pp. 470–471. The projected support argument is from
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §6.4,
(6) and the proof of (8).

Use $V=\mathbb R^n$ with Euclidean volume. Coordinates for complex parameters
are in $\mathbb C^n$ with the maximum norm, also used on real parts. The
`heightLaplace` transform of a compact smooth profile is

$$
L_f(z)=\int_V \exp\left(\sum_j z_j x_j\right)f(x)\,dx.
$$

It evaluates the negative-phase `compactHeightLaplace` at $-z$.
`HasHeightType f r` requires an entire transform, agreement with `heightHat f`
at $z=2\pi i u$ for every real frequency $u$, and for each natural $N$ some
$D>0$ such that

$$
|L_f(z)|(1+\|z\|)^N \leq D\exp(r\|\operatorname{Re} z\|)
\quad(z\in\mathbb C^n).
$$

The first clause of `HeightTypeStatement` gives a positive $r$ for every
compact $K\subset V$ that works for all smooth $f$ supported there. Only $D$
may depend on $f$ and $N$.

The second clause takes continuous real linear maps $p:V\to B$, $q:V\to C$
with $(p,q)$ injective. Fix a smooth compactly supported cutoff $b$ on $B$
and a compact $S\subset C$. There are a compact $K\subset V$ and a positive
$r$ such that for every smooth $F$ with $q(\operatorname{supp}F)\subset S$,
the product $f(x)=F(x)b(p x)$ is smooth, supported in $K$ and satisfies
`HasHeightType f r`. The input $F$ need not have compact support on $V$.

For a term of descent, these projections are to the heights of the two Levi
spaces. The product here uses the bilinear convention of MW. The conjugated
cutoff in Waldspurger gives the same construction with $\bar b$ as input.
Applying this statement to a weighted character requires smoothness and the
projected support assertion for that character, as well as injectivity for
the terms with nonzero descent coefficient.
