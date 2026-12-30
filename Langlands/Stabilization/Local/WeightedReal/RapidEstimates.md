# Uniform elliptic estimates from bounds on spectral values

`RapidEstimatesStatement` gives the analytic implication in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.2, pp. 470–472, (1) and (2) for a fixed inducing Levi. It uses the
hypotheses on values available in [WeightedDecay](WeightedDecay.md).

Let $V=\mathbb R^n$ and $B$ be Euclidean spaces with Euclidean measures.
Let $p:V\to B$ and $i:B\to V$ be adjoint linear maps. Fix a compact smooth
test $b$ on $B$, a complex module $T$ with a topology, and a nonnegative
size $m(\tau)$ on an index set. For a finite sum with coefficients $d_k$,
take linear forms $J_{k,\tau,v}$ on $T$, continuous in $v\in V$ on each
$f\in T$. Write $H_{k,\tau,f}$ for `heightCoefficient` of
$v\mapsto J_{k,\tau,v}(f)$. Assume for each summand that

* a continuous linear map $q_k$ to a real normed space sends the support of
  every $H_{k,\tau,f}$ into a fixed compact set $S_k$, and $(p,q_k)$ is injective,
* for every natural $N$ there is a continuous seminorm $\alpha_{k,N}$ on $T$
  satisfying
  $|J_{k,\tau,v}(f)|(1+m(\tau))^N(1+\|v\|)^N\leq\alpha_{k,N}(f)$
  for all $\tau,v,f$.

There is a complex linear family $F$ given by the entire transforms
$$
 F(f)_\tau(w)=\sum_k d_k\int_V e^{\sum_j w_j X_j}H_{k,\tau,f}(X)b(pX)\,dX.
$$
At $w=2\pi\mathrm i u$ this is
$\int_B \sum_k d_k J_{k,\tau,u+i(t)}(f)\,\widehat b(-t)\,dt$
with the positive sign in the hat. `EllipticEstimates` holds for a common
$r>0$. For every positive integer $N$, each slice times
$(1+\|w\|)^N e^{-r\|\operatorname{Re} w\|}$ is bounded, and on the imaginary
axis $(1+m(\tau)+\|w\|)^N|F(f)_\tau(w)|$ is bounded by a continuous seminorm
of $f$ independent of $\tau,w$.

This result uses `RapidProjectionStatement` to regularize by a preliminary
cutoff equal to one on the support of $b$ and `HeightDecayStatement` to
keep the seminorm bounds. This permits `HeightEstimatesStatement` to apply
without requiring spectral derivatives in the hypotheses. The descent
formula and verification of the hypotheses for a group are separate.
