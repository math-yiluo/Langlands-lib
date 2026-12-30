# Localization from rapidly decreasing spectral values

`RapidLocalizationStatement` is an analytic form of the localization and
almost compact extension in Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §6.4, pp. 132–135, especially (6), and
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, pp. 468–471. It treats scalar spectral distributions with pointwise
bounds of the kind in [WeightedDecay](WeightedDecay.md).

Let $M$ be a Hausdorff second countable real smooth manifold, $A$ a
Euclidean space, $B$ a finite-dimensional real normed space, and
$H:M\to B$, $p:A\to B$ smooth. Let $J_v$ be continuous complex linear
forms on the compact smooth tests on $M$ with `testTopology`. Suppose
$v\mapsto J_v(f)$ is continuous and $(1+\|v\|)^N|J_v(f)|$ is bounded for
each $f,N$. `SpectralModulation` requires that for each real covector
$\xi$ on $B$ there are $u\in A$ and $c\in\mathbb C$ satisfying
$$
 c\exp(2\pi\mathrm i\langle u,X\rangle)=\exp(\mathrm i\xi(pX)),\qquad
 J_v(\exp(\mathrm i\xi\circ H) f)=c J_{v+u}(f).
$$
The constant accommodates an affine origin of the projected height.

With Euclidean volume the integral
$$
 F_f(X)=\int_A \exp(-2\pi\mathrm i\langle v,X\rangle) J_v(f)\,dv
$$
converges absolutely, depends smoothly on $X$, and is continuous in $f$
at each $X$. For smooth $b:B\to\mathbb C$ it satisfies
$F_{(b\circ H)f}(X)=b(pX)F_f(X)$, and $p(\operatorname{supp}F_f)$ is
contained in $H(\operatorname{supp}f)$ for closed supports. For each $X$
there is a unique continuous complex linear extension $L_X$ to
`almostCompact` with `almostCompactTopology`. For every almost compact
$g$, $X\mapsto L_X(g)$ is smooth and
$F_{(b\circ H)g}(X)=b(pX)L_X(g)$ for every compact smooth $b$.

The pointwise bounds give smoothness by moments and continuity by
`SpectralBoundsStatement`. Localizing the coefficient by a compact smooth
factor in $X$ preserves the translation law on the inverse transform and
allows the use of `HeightLocalizationStatement`. A height cutoff equal to
one near $pX$ then gives smoothness for almost compact tests as well.
