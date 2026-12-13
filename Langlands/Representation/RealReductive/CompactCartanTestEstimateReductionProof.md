# Reduction of the compact Cartan estimate

`compactCartanTestEstimateReduction` proves `CompactCartanTestEstimateReductionStatement`. It deduces the uniform word estimates on the regular part of the elliptic Cartan ρ-cover from `CompactCartanTestL1Statement` and `CompactCartanTestRadialStatement`. The integral bound and the use of bounded residual orders are motivated by Wallach, *Real Reductive Groups I* (1988), §§7.4.3–6 and 7.A.4.2, printed pp. 244–247 and 278–280. The argument here uses a squared scaling parameter and the mean value theorem to recover the bounds at a regular point.

## Proof

Choose additive Haar measure on $V=\mathfrak h\cap{}^0\mathfrak g$ with its Borel measurable space. The integral hypothesis gives a neighborhood $U$ of zero, a constant $C$, an exponent $q$ and a Schwartz weight $s$. The radial hypothesis supplies smoothness on the regular set and a bound $b$ on residual word lengths.

Consider pairs $(f,x)$ of a compactly supported Schwartz function and a regular point of the ρ-cover. By `exists_regular_cones` in `CompactCartanRegularCones`, finitely many compact direction sets $K$ with nonempty interior suffice. On the piece for $K$, all $Y=t^2 y$ with $y\in K$ and $0<t\le1$ lie in $U$, and every positive root character at $x\exp^{\sim}Y$ is at distance at least $ct^2$ from one, for a common $0<c\le1$.

Pull the invariant integral back by the chart $Y\mapsto x\exp^{\sim}Y$. The inverse image of the regular locus is open, contains the dilates $t^2K$ including the vertex, and the pullback is smooth there by `contDiffAt_mul_rhoCoverExp`. The integral estimate on $t^2K$ with cutoff $ct^2$ has cost $C$ times the order-zero Schwartz seminorm of weight $s$. For each word, the radial identity replaces $f$ by finitely many compactly supported tests, keeping $x$ fixed and hence staying in the same piece. Each new cost is bounded by a constant times a finite sum of Schwartz seminorms of $f$. The chart formula `rhoCoverIteratedDerivative_mul_rhoCoverExp` identifies this identity with one for ordinary directional words.

Thus `Langlands.Analysis.ConeAverage.estimate` controls each word derivative at zero on the piece. Its common power of $t$ is $2(b+\dim V+q)$, independent of the word. The chart formula at zero gives back the derivative on the ρ-cover at $x$. Finally `controlled_cover` combines the finitely many controls into a single bound independent of $x$ and $f$.
