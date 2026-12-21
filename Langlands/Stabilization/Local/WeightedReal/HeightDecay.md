# Rapid decay after a projected height cutoff

`HeightDecayStatement` isolates the analytic implication in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 470–471,
from the estimate on the individual weighted characters after descent to (2).

Use the real frequency convention of [HeightFourier](HeightFourier.md), so
that the transform at $-t$ uses the character $e^{-2\pi i\langle X,t\rangle}$.
Let $i:B\to A$ be a continuous real linear map between real inner product
spaces with $B$ finite dimensional. For a complex smooth compactly supported
test $b$ on $B$, `cutoffMoment` is

$$
M_N=\int_B (1+\|i t\|)^N |\widehat b(-t)|\,dt,
$$

with Euclidean volume. The statement includes integrability for every natural
$N$, including zero. Neither injectivity nor an isometry condition on $i$ is
needed for this estimate.

Let $T$ be a complex module with a topology, $\mu$ any function from the index
set into a seminormed additive group, and $s$ a finite set. For $k\in s$
suppose the spectral functions $J_k(\tau,f,v)$ are continuous in $v\in A$ and
satisfy

$$
|J_k(\tau,f,v)|(1+\|\mu(\tau)\|)^N (1+\|v\|)^N\leq \alpha_k(f)
$$

for continuous seminorms on $T$. For complex coefficients $d_k$, put
$F=\sum_{k\in s}d_k J_k$. Then

$$
\Phi(\tau,f,u)=\int_B F(\tau,f,u+i t)\widehat b(-t)\,dt
$$

converges absolutely and equals the corresponding sum of `spectralCutoff`
values. Here $i t$ denotes application of the frequency map. The statement
gives the continuous seminorm $\beta=M_N\sum_{k\in s}|d_k|\alpha_k$ and
both bounds

$$
|\Phi|(1+\|\mu(\tau)\|)^N(1+\|u\|)^N\leq \beta(f),\qquad
|\Phi|(1+\|\mu(\tau)\|+\|u\|)^N\leq \beta(f).
$$

In MW the summands come from Levi subspaces with the test sent to a constant
term. The input seminorms here are already on the common test space. This
formulation retains their dependence on the support and permits a different
seminorm for each $N$. The group descent formula, the estimates before
integration and the realization of seminorms by invariant differential
operators on fixed supports are separate inputs to that application.
