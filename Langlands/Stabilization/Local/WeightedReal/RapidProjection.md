# Projected Fourier inversion from rapid decay of values

`RapidProjectionStatement` is an analytic lemma for the height cutoff in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, pp. 470–471. It connects the rapid bounds on imaginary parameters
with the Fourier inversion needed after descent.

Let $V=\mathbb R^n$ have Euclidean measure. A continuous $J:V\to\mathbb C$
with $|J(v)|(1+\|v\|)^N$ bounded for each natural $N$ is integrable,
and its negative Fourier transform $H=$ `heightCoefficient J` is smooth.
No bounds on derivatives of $J$ are assumed.

Take a finite-dimensional real inner product space $B$ with its Euclidean
measure, adjoint maps $p:V\to B$ and $i:B\to V$, and a continuous linear
map $q:V\to C$ into a real normed space. Suppose $(p,q)$ is injective and
$q(\operatorname{supp}H)$ is contained in a compact set. For a smooth compact
height test $b$ on $B$, the function $h(X)=H(X)b(pX)$ has compact support.
Then `spectralCutoff i J b.val` is Schwartz, has negative Fourier transform
$h$, and at every $u$ satisfies

$$
\int_B J(u+it)\,\widehat b(-t)\,dt
 = \int_V e^{2\pi\mathrm i\langle X,u\rangle} h(X)\,dX.
$$

Here $it$ denotes the image of $t$ by the adjoint map, and the hat is
`heightHat` with the positive sign. This formulation follows by using
moments to differentiate $H$, `HeightTypeStatement` for the compact support,
and `ProjectedFourierStatement` to identify the transform of the cutoff.
It requires no integrability hypothesis on $H$ itself.
