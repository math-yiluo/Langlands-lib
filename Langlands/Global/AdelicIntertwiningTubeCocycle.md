# Composition on a common region of absolute convergence

Let $n$ take a standard Levi $I$ to $J$, and $n'$ take $J$ to $L$.
For an automorphic input $\phi$ and the group, compact subgroup and
representation hypotheses of `exists_intertwiningTubeExpansion`,
`StandardParabolicFamily.exists_tubeCocycle` gives a real $R$ such that

$$M(n'n,\lambda)\phi=M(n',n\lambda)\bigl(M(n,\lambda)\phi\bigr)$$

as functions on the adelic group. Here $M$ denotes the actual untwisted
integral operator. `IsTubeCocycle` imposes the following conditions on
this equality. At $\lambda$, the real root functionals for the roots
inverted by $n$ or by $n'n$ must exceed $R$. At the transported parameter
$n\lambda$, the same bound must hold for the roots inverted by $n'$.
The theorem makes no assertion that the intersection is nonempty.

The proof applies `exists_intertwiningTubeExpansion` to $n$ and $n'n$ on
the original input and to $n'$ on each of the finitely many automorphic
output vectors for $n$. `HasMeromorphicExpansionOn.combine` concatenates
the latter families, padding coefficients by zero. Intersecting their
meromorphic domains once for each coefficient keeps the domain open and
dense in coordinates even for empty families. It contains the intersection
of the regions of agreement.

Choose a common upper bound for all thresholds. Full regularity implies
regularity on inverted roots, so the expansions meet the initial agreement
hypotheses of `intertwiningCocycle`. The three tube conditions place the
parameters in its domains. Replace the sums by the corresponding integral
operators, using `IsIwasawaCompact.intertwiningOperator_sum_mul` and
absolute convergence for each vector at the second step.
