# Proof of the exponential type of height Laplace transforms

`heightType` proves `HeightTypeStatement` of
`Langlands.Stabilization.Local.WeightedReal.HeightType` (see
[HeightType](HeightType.md)). That statement is the analytic input for
estimate (1) in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, V.1.2, pp. 470–471. The notation is that of the statement
page: $V=\mathbb R^n$ with Lebesgue measure, $\mathbb C^n$ with the maximum
norm (also used on real parts), $\langle z,x\rangle=\sum_j z_jx_j$, and

$$
L_f(z)=\int_V e^{\langle z,x\rangle}f(x)\,dx
$$

for `heightLaplace f z`. A pointwise bound on the integrand gives the
exponential type. Integration by parts in the coordinate directions gives the
polynomial decay. The proof uses no Paley–Wiener theorem.

## The uniform exponential type

`type_of_compact` treats a compact set $K\subset V$. The continuous function
$x\mapsto\sum_j|x_j|$ is bounded on $K$
(`IsCompact.exists_bound_of_continuousOn`). Let $r$ be the maximum of $1$ and
such a bound. Then $r>0$, and $r$ depends only on $K$.

`phase_bound`: if $\sum_j|x_j|\le r$, then for every $z\in\mathbb C^n$

$$
\bigl|e^{\langle z,x\rangle}\bigr|
=e^{\sum_j x_j\operatorname{Re}z_j}
\le e^{\sum_j|x_j|\,\|\operatorname{Re}z\|}
\le e^{r\|\operatorname{Re}z\|}.
$$

`laplace_bound`: let $f$ be continuous with compact support, and let
$\sum_j|x_j|\le r$ on the support of $f$. Since $f$ vanishes off its support,
integrating the previous bound gives

$$
|L_f(z)|\le\|f\|_{L^1}\,e^{r\|\operatorname{Re}z\|}
\qquad(z\in\mathbb C^n).
$$

## Rapid bounds

Let $e_j$ be the $j$-th coordinate vector of $V$ (`direction j`) and
$\partial_jf(x)=Df(x)e_j$ (`partialHeight j f`). By `partialHeight_smooth`,
$\partial_jf$ is smooth when $f$ is. The derivative of
$x\mapsto e^{\langle z,x\rangle}$ in the direction $e_j$ is
$z_je^{\langle z,x\rangle}$ (`phase_deriv`).

`laplace_partialHeight`: let $f$ be smooth with compact support. The products
$e^{\langle z,x\rangle}f$, $z_je^{\langle z,x\rangle}f$ and
$e^{\langle z,x\rangle}\partial_jf$ are continuous with compact support, so
they are integrable. Mathlib's integration by parts along a direction
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gives

$$
L_{\partial_jf}(z)=-z_j\,L_f(z).
$$

`laplace_rapid` fixes $K$ and the $r$ above. By induction on $N$ it proves
that every smooth $f$ with support in $K$ has some $D>0$ such that

$$
|L_f(z)|(1+\|z\|)^N\le D\,e^{r\|\operatorname{Re}z\|}
\qquad(z\in\mathbb C^n).
$$

The induction hypothesis covers all such $f$ at once. For $N=0$ take
$D=\|f\|_{L^1}+1$ and use `laplace_bound`. For the induction step, each
$\partial_jf$ is smooth and supported in $\operatorname{supp}f\subset K$
(`tsupport_fderiv_apply_subset`). The hypothesis therefore gives a constant
$D$ for $f$ and a constant $c_j$ for each $\partial_jf$. Write
$E=e^{r\|\operatorname{Re}z\|}$. Then

$$
|L_f(z)|(1+\|z\|)^{N+1}
=|L_f(z)|(1+\|z\|)^N+|L_f(z)|(1+\|z\|)^N\|z\|.
$$

The first term is at most $DE$. For the second, combine
$\|z\|\le\sum_j|z_j|$ (`pi_norm_sum`) with the integration by parts identity:

$$
|L_f(z)|(1+\|z\|)^N\|z\|
\le\sum_j|L_{\partial_jf}(z)|(1+\|z\|)^N
\le\sum_jc_jE.
$$

So $D+\sum_jc_j$ works for $N+1$ with the same $r$. When $n=0$ the sums are
empty and the argument is unchanged.

## Entirety and agreement on the imaginary axis

$L_f$ is `compactHeightLaplace f` composed with $z\mapsto-z$. Thus it is
entire for continuous compactly supported $f$ by
`differentiable_compactHeightLaplace`.

`heightLaplace_axis`: for $u\in V$ the point $-2\pi iu$ is
`shiftedHeightParameter 0 (-u)`. The weighted profile
`heightWeightedProfile f 0` equals $f$. So
`compactHeightLaplace_shifted_eq_fourier`, with real shift $0$ and frequency
$-u$, gives $L_f(2\pi iu)=\mathcal Ff(-u)$ for Mathlib's Fourier transform
$\mathcal F$. By `Real.fourierInv_eq_fourier_neg` this is the inverse
Fourier transform

$$
\mathcal F^{-1}f(u)=\int_V e^{2\pi i\langle x,u\rangle}f(x)\,dx,
$$

which is `heightHat f u` by the definitions (`Real.fourierInv_eq`). This
holds for every $f$.

Together, for smooth $f$ with support in $K$ (hence with compact support),
these three parts give `HasHeightType f r` with the $r$ of
`type_of_compact`. This is the first clause of `HeightTypeStatement`.

## The support assertion under joint injectivity

Let $p:V\to B$ and $q:V\to C$ be continuous linear maps with $(p,q)$
injective. Let $b$ be a test function on $B$ and $S\subset C$ compact. Since
$V$ is finite-dimensional, the injective linear map $(p,q):V\to B\times C$ is
a closed embedding (`LinearMap.isClosedEmbedding_of_injective`). The support
of $b$ is compact. Hence

$$
K=(p,q)^{-1}\bigl(\operatorname{supp}b\times S\bigr)
$$

is compact, and the first clause gives an $r>0$ for $K$.

Let $F$ be smooth with $q(\operatorname{supp}F)\subset S$, and put
$f=F\cdot(b\circ p)$. The function $b$ is smooth as a map of manifolds
modeled on $B$, hence `ContDiff` (`contMDiff_iff_contDiff`), and $p$ is
linear, so $f$ is smooth. The support of a product lies in the support of
each factor, and $\operatorname{supp}(b\circ p)\subset
p^{-1}(\operatorname{supp}b)$ (`tsupport_comp_subset_preimage`). Thus every
$x\in\operatorname{supp}f$ has $p(x)\in\operatorname{supp}b$ and
$q(x)\in S$, that is, $x\in K$. The first clause then gives
`HasHeightType f r`. Here $K$ and $r$ depend on $p$, $q$, $b$ and $S$, but
not on $F$. The function $F$ itself need not have compact support.
