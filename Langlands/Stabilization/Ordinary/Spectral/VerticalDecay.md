# Vertical decay of compactly supported multipliers

Arthur, *A stable trace formula III*, §4, p. 49, chooses the spectral cutoff
using rapid decay on a strip. In Lemma 4.3 and its application (pp. 54–55,
60–61), the transform also occurs along the imaginary directions of a Levi.
This module derives the analytic facts about the multiplier in these arguments.
The Schwartz densities in Lemma 4.3 depend on the test function and require
separate results.

Work on a finite-dimensional real inner product space $V$ with Euclidean
volume. For $f\in C_c^\infty(V)$ write $L_f(z)=\int_V e^{z(v)}f(v)\,dv$
for the positive-exponent transform of `Spectral.Laplace`. Here $z$ is a
complex-valued real linear functional. Define `twist` by
$T(\xi)(v)=2\pi i\langle v,\xi\rangle$.

* `laplace_schwartz` realizes $\xi\mapsto L_f(z+T(\xi))$ as a Schwartz
  function varying continuously with $z$ in the Schwartz topology. Indeed
  $(z,v)\mapsto e^{z(v)}f(v)$ is jointly smooth and supported in the fixed
  compact set $\operatorname{tsupp} f$ in its second variable. Apply
  `schwartzCompactFamilyContinuity` and then the continuous inverse Fourier
  transform. Its positive sign accounts for the choice of $T$.
* `laplace_restrict` gives the Schwartz function on a parameter space $Y$
  after precomposition with any linear isometry $Y\to V$. Such a map is
  antilipschitz, so Schwartz pullback applies.
* `laplace_uniform_decay` bounds $\|\xi\|^n |L_f(z+T(\xi))|$ uniformly in
  $\xi$ and in $z$ on a compact set for every natural $n$. The order-zero
  derivative seminorm with weight $n$ is continuous on Schwartz space.
* `laplace_tail` gives, for any real $r$ and $\varepsilon>0$, an $R$ such
  that $|L_f(z)|\le\varepsilon$ whenever $\|\Re z\|\le r$ and
  $\|\Im z\|\ge R$. Riesz representation splits $z$ into its real part
  and $T(\xi)$ with $\|\Im z\|=2\pi\|\xi\|$. Apply the preceding bound
  with $n=1$ on the image of the compact real ball and take
  $R=2\pi\max(C,1)/\varepsilon$ for its bound $C$.

The strip bound for the support of the spectral distributions and the
identification of their parameter spaces with these coordinates are separate
representation-theoretic inputs.
