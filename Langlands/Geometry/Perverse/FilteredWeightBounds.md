# Weight bounds for a complex with filtered perverse cohomology

Work over a finite field with $\ell$ invertible. Let $X$ be a separated
scheme of finite type, fix an embedding
$\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$, and let $K$
be a bounded constructible complex on $X$.

`FilteredPerverseCohomology` requires each ${}^pH^i K$, considered in
perverse degree zero, to have an `ArithmeticWeightFiltration`. Each
filtration is finite with pure factors of nondecreasing real weights.
The weights and lengths may vary with $i$.

Under this hypothesis `FilteredWeightBoundsStatement` characterizes
the arithmetic weight bounds for $K$. For each real $w$, the upper
bound $w$ is equivalent to the upper bound $w+i$ on ${}^pH^i K$ for
every $i$. The same equivalence holds for the lower bounds. Therefore
`ArithmeticPure` of weight $w$ is equivalent to `GradedPure` of weight
$w$. Each bound on $K$ is preserved by both perverse truncations at
every integer. In particular the graded purity assumption in
`GeometricSplittingStatement` follows for a pure $K$ satisfying the
filtration hypothesis.

These are the estimates of Beilinson, Bernstein and Deligne,
*Faisceaux pervers*, Astérisque 100 (1982), Theorem 5.4.1 and
Corollary 5.4.4, printed pp. 141–142, with the filtration input
made explicit for this complex. The filtration hypothesis is
motivated by Theorem 5.3.5, printed p. 136. Existence of such
filtrations on perverse cohomology is separate from this statement.
