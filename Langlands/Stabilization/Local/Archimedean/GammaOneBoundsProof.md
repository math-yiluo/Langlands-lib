# Vertical bounds for $\Gamma_1$ and its derivatives

`gammaOneBounds` proves [GammaOneBoundsStatement](GammaOneBounds.md) for
`gammaOneReg`, the holomorphic extension at zero. For each $B\in\mathbb R$,
$\delta>0$ and $n\in\mathbb N$ it gives a bound for $|\Gamma_1^{(n)}(s)|$
uniform in $s$ subject to

$$
 |\Re s|\le B,\qquad |s-k|\ge\delta \quad(k\in\mathbb Z\setminus\{0\}).
$$

The distance condition is in the complex plane. Thus a vertical line
through a pole is allowed away from the pole itself. The theorem also gives
holomorphy and a bound for each order on $K+i\mathbb R$ for every compact
$K\subset\mathbb R$ avoiding the nonzero integers. In particular $K=\{0\}$
gives the entire imaginary axis.

This is the single-factor estimate underlying Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4 (5),
printed p. 1070 (PDF p. 510). The full assertion in (5) concerns a span
of products in several variables. See [GammaOneTube](GammaOneTube.md) for
a formulation that allows for cancellations among terms.

## A summable majorant independent of the imaginary part

Write $z=1+s/2$, $w=(1+s)/2$ and $D=1+(B+1)/\delta$.
For $a=z,w$ we have $2a=s+j$ with $j=2,1$ respectively. For every
$m\in\mathbb N$, `inverse_bound` uses the integer $-j-2m$ to obtain
$2|a+m|\ge\delta$. Also $\Re a\ge (1-B)/2$, so

$$
 m+1\le |a+m|+\frac{B+1}{2}\le D|a+m|.
$$

Here $B\ge0$ follows from the existence of the point $s$. Thus both
reciprocals have norm at most $D/(m+1)$, and neither $z$ nor $w$ is a
nonpositive integer.

With $\psi=\Gamma'/\Gamma$, the first part of `gammaOneSeries` in
`GammaOneSeriesProof` gives

$$
 F(s)=\psi(z)-\psi(w)=\sum_{m\ge0}\left(\frac1{w+m}-\frac1{z+m}\right).
$$

Since $z-w=1/2$, the summand equals $1/(2(w+m)(z+m))$.
In `digamma_bound`, `HasSum.norm_le_of_bounded` bounds $|F(s)|$ by the
sum of $D^2/(2(m+1)^2)$. The hypotheses on $s$ also hold for $-s$ by
replacing $k$ with $-k$. Now `value_bound` uses
$\Gamma_1(s)=(F(s)+F(-s))/4$ and the triangle inequality.

## Cauchy's estimate and compact real parts

Set $r=\delta/2$. Every point of the closed disc of radius $r$ about $s$
has distance at least $r$ from every nonzero integer. Holomorphy there
follows from the third part of `gammaOne_spec` in `GammaOneProof`. On the
boundary, $|\Re\zeta|\le |\Re s|+|\zeta-s|\le B+r$, so `value_bound`
with parameters $(B+r,r)$ supplies a common bound $C$ on all these circles.
In `derivative_bound`,
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` gives
$n!C/r^n$ at each center, including order zero.

For the tube, `gammaOne_spec` applies directly since $s=k$ would imply
$k=\Re s\in K$. The nonzero integers form a closed subset of $\mathbb R$
by the closed embedding of $\mathbb Z$. Compactness gives a closed
$\delta$-neighborhood of $K$ disjoint from this subset for some $\delta>0$,
and a bound $B$ for $|x|$ on $K$. If $\Re s\in K$ then
$|s-k|\ge |\Re s-k|\ge\delta$ for every nonzero integer $k$, so the
strip estimate applies on the whole tube.

The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
