# The tangent quotient of the dual Dieudonné lattice

Let $M$ be a Dieudonné module over $W=W(k)$. In the rational dual let $N$ be the functionals integral on $M$. Define `upperDual` to be those integral on $FM$. This is precisely $\Phi N$, where $\Phi$ is the dual Frobenius of `HarrisKottwitzDualPeriod`. Indeed $(\Phi x)(Fz)=\sigma(x(z))$, and Witt Frobenius preserves and reflects integrality.

The map `boundary` sends $x\in\Phi N$ to the functional
$$
[z]\longmapsto p x(z)\bmod p
$$
on $M/FM$. Since $FV=p$, the values of $px$ on $M$ are integral, and its values on $FM$ are divisible by $p$. We restrict to an integral functional using `dual_baseChange_iff` and apply `cotangentReduction`. Evaluation shows this map is semilinear for $W\to k$ and compatible with precomposition by operators inducing specified maps on $M/FM$.

Its kernel is $N$ by divisibility of individual evaluations. For surjectivity, lift the given functional on the quotient by `cotangentReduction_surjective`, extend scalars and divide by $p$. The vanishing modulo $p$ on $FM$ ensures the resulting functional belongs to `upperDual`.
