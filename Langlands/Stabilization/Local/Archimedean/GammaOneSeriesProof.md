# The ordered series for $\Gamma_1$

`gammaOneSeries` proves both parts of
[`GammaOneSeriesStatement`](GammaOneSeries.md). The first part gives a
`HasSum` identity for the difference of two digamma values. The second
part recovers the series printed between (4) and (5) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4, p. 1070
(PDF p. 510). For $s\in\mathbb C$ outside the nonzero integers, it gives

$$
 S_N(s)=\sum_{k=1}^N(-1)^k\frac{k}{s^2-k^2}
 \longrightarrow \operatorname{gammaOneReg}(s).
$$

The distinction between the two limits matters. `HasSum` takes the limit
over all finite subsets of $\mathbb N$. For $S_N$ we keep the given order,
since the absolute value of its $k$th term is asymptotic to $1/k$.

## The digamma difference from Euler's limit

Let $z,w$ lie outside $\{0,-1,-2,\ldots\}$. For $|t|<1$ restrict to the
open neighbourhood of zero where $1/\Gamma(z+t)$ and $1/\Gamma(w+t)$
are both nonzero. The reciprocal gamma function is entire, and these
conditions ensure that the shifted arguments avoid the poles. Put

$$
 F_n(t)=1+\frac{t(z-w)}{(z+t+n)(w+n)}
       =\frac{(z+n)(w+t+n)}{(z+t+n)(w+n)}.
$$

The correction $F_n(t)-1$ is `ratioTerm z w n t`. For
$n>2(|z|+1+|w|)$ the reverse triangle inequality bounds each denominator
factor below in norm by $n/2$. Hence `ratio_bound` gives
$|F_n(t)-1|\le 4|z-w|/n^2$ throughout the neighbourhood.
`Summable.hasProdLocallyUniformlyOn_nat_one_add` now gives a locally
uniform limit $g$ of the finite products, indexed by all finite subsets.

To identify $g$, take initial products. For $N\ge 1$ write
$G_N(a)=N^a N!/\prod_{j=0}^N(a+j)$, Mathlib's `Complex.GammaSeq a N`.
The powers and factorials cancel in `finite_ratio`, giving

$$
 \prod_{n=0}^N F_n(t)=
 \frac{G_N(z+t)}{G_N(w+t)}\frac{G_N(w)}{G_N(z)}.
$$

By `Complex.GammaSeq_tendsto_Gamma` and nonvanishing of the limiting
denominators, `ratio_limit` identifies $g(t)$ with
$\Gamma(z+t)\Gamma(w)/(\Gamma(w+t)\Gamma(z))$ on the neighbourhood.

Each $F_n$ is holomorphic there and $F_n(0)=1$, so $g(0)=1$.
`Complex.logDeriv_tendsto` applies to the original net of finite products
at zero. The logarithmic derivative of each product is the sum of the
logarithmic derivatives of its factors. At zero they are

$$
 \frac{F_n'(0)}{F_n(0)}=\frac{z-w}{(z+n)(w+n)}
 =\frac{1}{w+n}-\frac{1}{z+n}.
$$

The logarithmic derivative of $g$ at zero is $\psi(z)-\psi(w)$, where
$\psi=\Gamma'/\Gamma$. This proves `digamma_difference_hasSum` directly
with the finite-subset filter.

## From pairs to all partial sums

Write $a_k=\operatorname{gammaOneTerm}(s,k)$. For $k\ge 1$ both
$k+s$ and $k-s$ are nonzero, so `term_fraction` gives

$$
 a_k=\frac{(-1)^{k+1}}{2}
 \left(\frac{1}{k+s}+\frac{1}{k-s}\right).
$$

Set $z_\pm=1\pm s/2$ and $w_\pm=(1\pm s)/2$. If one of these four
arguments equalled $-n$ for $n\ge 0$, then $s$ would be one of
$\pm(2n+2)$ or $\pm(2n+1)$. Thus both digamma differences apply.
`term_odd` and `term_even` yield

$$
 a_{2n+1}+a_{2n+2}=\frac14\sum_{\sigma\in\{+,-\}}
 \left(\frac{1}{w_\sigma+n}-\frac{1}{z_\sigma+n}\right).
$$

Adding the two `HasSum` identities and dividing by four gives `pairs_sum`,
whose sum is exactly `gammaOneReg s`. The shift by one in $z_\pm$ is
what permits $s=0$. Away from zero the two corrections from the digamma
recurrence cancel in the printed expression. At zero the shifted
arguments are $1$ and $1/2$, and the terms are $(-1)^{k+1}/k$.

`sum_even` identifies $S_{2N}$ with the first $N$ pairs by induction.
The extra term of $S_{2N+1}$ is
$((w_++N)^{-1}+(w_-+N)^{-1})/4$, which tends to zero as each
denominator escapes every bounded set. Both subsequences therefore
have the same limit. For each $m$, taking $N=\lfloor m/2\rfloor$ gives
$S_m=S_{2N}$ or $S_m=S_{2N+1}$. Since $N$ tends to infinity with $m$,
this proves convergence of the full sequence.
