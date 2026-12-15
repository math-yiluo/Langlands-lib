# Dominated convergence for contracting double-coset tests

Let $G$ be a second countable locally compact Hausdorff nonarchimedean group with Borel Haar measure $\mu$. Fix a compact open subgroup $K$ and subgroups $N,M,O$ with $N,M$ closed and $M$ normalizing $N,O$. Suppose every positive power $g^k$ commutes with $M$ and satisfies `IsIwahoriContraction` for these three subgroups at $K$ and at arbitrarily small open subgroups. Let $\theta,d$ be measurable locally integrable complex functions invariant under conjugation by $K$. For $q\in\mathbb C$, $B\in\mathbb R$, assume that for each $m\in H=K\cap M$ the sequence $q^k\theta(mg^k)$ tends to zero and has norm at most $B|d(mg)|$ for $k\ge1$.

`kpContractingDomination` proves `KPContractingDominationStatement` by showing

$$
q^k\int_G\operatorname{kpContractingTest}(\mu,K,g,k)(x)\theta(x)\,d\mu(x)\longrightarrow 0.
$$

This internal consequence of `kpContractingIntegral` uses that formula first at $k=1$. If $m\mapsto d(mg)$ failed to be integrable for probability Haar measure on $H$, adding one would preserve this failure. Lean's Bochner integral would give zero for both functions. On $G$ the corresponding integrands are integrable by compact support of the test and local integrability, so their integrals differ by the integral of the test. The formula applied to the constant one gives this last integral as one, a contradiction. The bound is therefore integrable on $H$. Dominated convergence there and the averaging formula for each positive $k$ give the result.
