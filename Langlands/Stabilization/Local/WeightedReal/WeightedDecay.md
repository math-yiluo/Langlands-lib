# Uniform rapid decay of twisted weighted traces

`WeightedDecayStatement` considers a real reductive group, a twisted space,
a character $\omega$, a base point $\delta$ and a Haar measure. Smooth compactly
supported complex tests on $G$ represent tests in the chart $g\mapsto g\delta$.
For a family of $\omega$-representations indexed by $\tau$ and a Euclidean
frequency $v\in A$, write $\pi$ for the ordinary representation and $T$ for the
twist at $\delta$, suppressing the indices. The weight $W$ is complex linear
on a subspace $D$ of the representation space. `IsWeightedTraceValue` for
$U=\pi(f)T$ requires $U$ to land in $D$ and $WU$ to be a bounded trace-class
operator having the specified trace.

## Hypotheses

* Each $\pi$ is unitary and admissible, with finite $K$-multiplicities at most
  $C$ times the type dimension for the given maximal compact $K$.
* Each weight has closed graph and satisfies `FiniteSobolevBound` with the
  **same** complex enveloping element $z$. The nonnegative bound $M$, the
  multiplicity constant $C$ and the twist may vary. For a given nonnegative
  size $m(\tau)$ the product $\|T\|M\max(C,0)$ is bounded above by a fixed
  polynomial majorant $p(1+m(\tau)+\|v\|)^d$ with $p$ a scalar.
* For every $\tau$ and each smooth compact test whose left $K$-translates span
  a finite-dimensional space, there is a continuous function of $v$ giving
  the weighted trace values.
* A specified scalar infinitesimal character on each Harish-Chandra module
  has parameter $\Lambda(\tau,v)$ for a fixed split Cartan $H$ of the complex
  Lie algebra. A complex seminorm $q$ on the dual of $H$ and $b>0$ satisfy
  $1+m(\tau)+\|v\|\le b(1+q(\Lambda(\tau,v)))$ throughout the family.

## Conclusions and scope

There are complex linear distributions $J_{\tau,v}$ on all smooth compact tests
with the required weighted trace values. They are continuous in $v$ on every
test. Write $F_{\tau,f}(v)=J_{\tau,v}(f)$. For every natural $N$ a continuous
seminorm $\alpha$ on the test space with `testTopology` satisfies
$$|F_{\tau,f}(v)|(1+m(\tau))^N(1+\|v\|)^N\le\alpha(f).$$
The functions are integrable for Euclidean volume. A second continuous seminorm
for each $N$ bounds both the integral of the absolute value and the absolute
value of `heightCoefficient` at every $X$, each multiplied by $(1+m(\tau))^N$.
The coefficient uses $\exp(-2\pi i\langle v,X\rangle)$ and is continuous in
$f$ for fixed $\tau,X$.

This is a derived criterion for the estimate on an individual summand preceding
the cutoff convolution in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, V.1.2, pp. 470–471, in the proof of (2). The finite-vector
bound gives initial growth and the scalar central relations supply powers of
decay. For the application one must verify these hypotheses for the actual
intertwining family, compare the parameter sizes and describe seminorms on
fixed supports by invariant derivatives. The criterion concerns the traces
before the descent sum and cutoff.
