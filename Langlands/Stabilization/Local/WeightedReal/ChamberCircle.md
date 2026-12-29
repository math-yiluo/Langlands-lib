# A circle estimate for weighted limits

Fix a root set $R$, a Levi space $a$, and a real direction $\xi$ with
$\theta_S(\xi)\ne 0$ for every parabolic chamber $S$. Suppose that the
weighted sum of chamber functions $B_S$ with values in a complex normed space
has limit $W$ through the common regular locus at zero. For each $S$, suppose
that a function $F_S$ analytic on a neighborhood of the closed complex disk
of radius $r>0$ about zero agrees with $B_S(t\xi)$ for small nonzero real
$t$. Write $d=\dim_{\mathbb R}(\mathrm{relativeSpace}(R,a))$.

`ChamberCircleStatement` gives an analytic extension across zero of

$$
z^{-d}\sum_S \theta_S(\xi)^{-1}F_S(z)
$$

on this disk, with value $W$. If $\|F_S(z)\|\le M_S$ on the circle
$|z|=r$, then

$$
\|W\|\le r^{-d}\sum_S |\theta_S(\xi)|^{-1}M_S.
$$

This auxiliary estimate toward Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.1.2, pp. 470–471, (2), uses homogeneity
of the chamber denominators and the maximum modulus principle. In particular
one may take the operator norm on a compact type and the real limit from
`ContinuedWeightStatement`. The constant has no dimension factor. A disk of
radius $c/L$ with $c,L>0$ costs $(L/c)^d$ in the estimate. The existence of
such disks and the circle bounds for a particular family of normalized
intertwiners are separate hypotheses.
