# Restriction and the nonzero locus

For a bounded constructible complex $K$ on $X$, let $S$ denote
`nonzeroLocus ℓ K`.
By `isZero_iff_stalks`, on a Noetherian space $X$ the complex is nonzero
exactly when $S$ is nonempty. For any immersion $j:U\hookrightarrow X$,
`isZero_stalk_pull_iff` compares vanishing at $u$ and $j(u)$ in each degree.
Taking the union of the nonzero loci over all degrees gives
$$
\operatorname{nonzeroLocus}(j^*K)=j^{-1}S.
$$
Thus, when $U$ is Noetherian, `nonzeroLocus_meets_iff` detects whether
$j^*K$ is nonzero by testing whether $S$ meets $j(U)$. The closure of $S$
does not enter this test.

The same test applies to the underlying complex of a perverse sheaf.
Indeed, `isZero_heart_iff` transfers vanishing between the heart and its
ambient category. The full inclusion preserves zero objects and reflects
vanishing of the identity morphism.
