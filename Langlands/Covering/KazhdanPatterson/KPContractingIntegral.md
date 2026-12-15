# Integration against contracting double-coset tests

In a second countable locally compact Hausdorff nonarchimedean group with Borel Haar measure $\mu$, take a compact open subgroup $K$ and subgroups $N,M,O$ with $N,M$ closed and $M$ normalizing $N,O$. Let $t=g^k$ commute with $M$ and satisfy `IsIwahoriContraction K N M O t`. Assume every open subgroup contains an open subgroup with that contraction for the same $t,N,M,O$. For a measurable locally integrable complex function $f$ invariant under conjugation by $K$, `kpContractingIntegral` proves `KPContractingIntegralStatement`, namely

$$
\int_G \operatorname{kpContractingTest}(\mu,K,g,k)(x)f(x)\,d\mu(x)
  = \int_{K\cap M} f(mt)\,dm
$$

with probability Haar measure on $K\cap M$.

This is an internal consequence of `ContractingAverage.contractingMeasure` and the finite coset decomposition used in `BaseChange.integratedAction_doubleCosetIndicator_of_mem_fixedVectors`. The proof of `integral_kpContractingTest` partitions $KtK$ into $atK$ with $a$ running through representatives of $K/(K\cap tKt^{-1})$. On each coset left invariance reduces the integral to that of $f(atx)$ on $K$. Conjugating by $x$ replaces the integrand by $f(xat)$, and right invariance of probability Haar on $K$ removes $a$. Each coset contributes the same probability average times $\mu(K)$, so the normalization cancels exactly.

For each small open subgroup choose a contraction subgroup $J$ inside it. The open sets of points outside $N$ or carried into $J$ by conjugation by $t^i$ increase with $i$ and cover $K$. Compactness gives a single $i$ valid on $K\cap N$, as required by `contractingMeasure` to reduce the probability average to the Levi subgroup.
