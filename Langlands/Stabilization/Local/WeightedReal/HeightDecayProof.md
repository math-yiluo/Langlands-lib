# Integration of the rapid bound after a projected cutoff

`heightDecay` proves `HeightDecayStatement` of
`Langlands.Stabilization.Local.WeightedReal.HeightDecay` (see
[HeightDecay](HeightDecay.md)). This is the analytic estimate after descent in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2, printed pp. 470–471: the step from the bound on the
individual weighted characters to estimate (2) for the function
$\phi_{f',b,\tau}$.

The notation is that of `HeightDecay` and `HeightFourier`. $i:B\to A$ is the
continuous real linear frequency map, $b$ is a complex smooth compactly
supported test on $B$, $\widehat b$ is `heightHat`, the transform with the
character $e(\langle X,t\rangle)$, and
$M_N=\int_B(1+\|it\|)^N|\widehat b(-t)|\,dt$ is `cutoffMoment`. Here $it$
denotes application of $i$, and all integrals are Bochner integrals for
Euclidean volume.

## Schwartz moments of the kernel

The private lemma `cutoff_kernel` shows that $t\mapsto\widehat b(-t)$ is
continuous and that $(1+\|it\|)^N|\widehat b(-t)|$ is integrable for every
natural $N$, including $N=0$. This is the first conjunct of the statement.

A compactly supported smooth function is a Schwartz function (Mathlib's
`HasCompactSupport.toSchwartzMap`); call it $g$. Since `heightHat` uses the
positive character, `heightHat b` is Mathlib's inverse Fourier transform of
$b$ (`Real.fourierInv_eq`), so by `Real.fourierInv_eq_fourier_neg`
the function $t\mapsto\widehat b(-t)$ is the ordinary Fourier transform
$\mathcal F g$. This transform is again a Schwartz function, hence continuous.

For a Schwartz function $h$ on $B$, the private lemma `moment_schwartz`
proves that $(1+\|it\|)^N\|t\|^k|h(t)|$ is integrable for all $N$ and $k$, by
induction on $N$ with $k$ arbitrary. At $N=0$ these are the absolute moments
$\|t\|^k|h(t)|$, integrable by `SchwartzMap.integrable_pow_mul`. In the
induction step the operator norm bound $\|it\|\le\|i\|\,\|t\|$ gives
$$
(1+\|it\|)^{N+1}\|t\|^k|h(t)|
\le (1+\|it\|)^N\|t\|^k|h(t)|+\|i\|\,(1+\|it\|)^N\|t\|^{k+1}|h(t)|,
$$
whose two terms are integrable by the induction hypothesis at $k$ and $k+1$.
Taking $h=\mathcal F g$ and $k=0$ gives the integrability of the moment.

MW argue instead with the pointwise bound
$|\widehat b(\lambda)|\le c(1+|\lambda|)^{-N-a_{\tilde M}-1}$ and the
convergence of $\int(1+|\lambda|)^{-a_{\tilde M}-1}d\lambda$. The Lean proof
uses the integrated moment $M_N$ directly, which also covers a frequency map
$i$ that is neither injective nor isometric.

## Absolute convergence and the bound for one function

The private lemma `weight_shift` is the inequality
$$
1+\|u\|\le(1+\|u+v\|)(1+\|v\|),
$$
raised to the power $N$, which follows from $\|u\|\le\|u+v\|+\|v\|$. It is
the inequality $1+|\nu|\le(1+|\nu+\lambda|)(1+|\lambda|)$ of MW, p. 471.

The private lemma `cutoff_one` treats a single continuous function $J$ on $A$
with constants $m\ge0$ and $a$ such that
$|J(v)|(1+m)^N(1+\|v\|)^N\le a$ for all $v$. Put
$w=(1+m)^N(1+\|u\|)^N\ge1$. By `weight_shift` with $v=it$,
$$
w\,|J(u+it)\widehat b(-t)|
\le (1+\|it\|)^N|\widehat b(-t)|\cdot |J(u+it)|(1+m)^N(1+\|u+it\|)^N
\le (1+\|it\|)^N|\widehat b(-t)|\,a .
$$
Since $w\ge1$, the integrand $t\mapsto J(u+it)\widehat b(-t)$, which is
continuous, is dominated by an integrable function; this is absolute
convergence. The triangle inequality for the integral and integration of the
displayed bound then give
$$
|\textstyle\int_B J(u+it)\widehat b(-t)\,dt|\,(1+m)^N(1+\|u\|)^N\le M_N\,a .
$$

## The finite sum and the seminorm

The private lemma `weighted_seminorm` constructs
$\beta=M_N\sum_{k\in s}|d_k|\alpha_k$ as a seminorm: a nonnegative scalar
multiple of a finite sum of nonnegative multiples of seminorms. Its values
are given by that formula, so it is continuous as a finite sum of continuous
functions multiplied by constants. Here $M_N\ge0$ as the integral of a
nonnegative function.

In `heightDecay`, fix $\tau$, $f$ and $u$, and let
$F=\sum_{k\in s}d_kJ_k(\tau,f,\cdot)$. Applying `cutoff_one` to each $J_k$
with $m=\|\mu(\tau)\|$ and $a=\alpha_k(f)$ shows that every summand
$t\mapsto d_kJ_k(\tau,f,u+it)\widehat b(-t)$ is integrable, so the integral
of the finite sum is the sum of the integrals (`integral_finsetSum`). This
gives
$$
\int_B F(u+it)\widehat b(-t)\,dt=\sum_{k\in s}d_k\int_B J_k(\tau,f,u+it)\widehat b(-t)\,dt .
$$
The function $F$ is continuous, and the triangle inequality for the sum gives
$|F(v)|(1+\|\mu(\tau)\|)^N(1+\|v\|)^N\le\sum_{k\in s}|d_k|\alpha_k(f)$.
Applying `cutoff_one` to $F$ with this constant gives the absolute
convergence for $F$ and the bound by $\beta(f)$ with the weight
$(1+\|\mu(\tau)\|)^N(1+\|u\|)^N$. Finally
$$
1+\|\mu(\tau)\|+\|u\|\le(1+\|\mu(\tau)\|)(1+\|u\|),
$$
raised to the power $N$, gives the bound with the combined weight
$(1+\|\mu(\tau)\|+\|u\|)^N$ of estimate (2).

## Sources

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`,
  V.1.2, printed pp. 470–471: estimate (2), the bound on
  $J^{\tilde M'}_{\tilde L}$ that they cite from Waldspurger, *La formule
  des traces locale tordue*, §5.2, the triangle inequality for the weights
  and the Schwartz bound for $\widehat b$.
