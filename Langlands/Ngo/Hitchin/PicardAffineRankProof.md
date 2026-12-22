# Computing the affine rank from the Picard kernel

`picardAffineRankComparison` proves `PicardAffineRankComparisonStatement`. This is the dimension argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.9.3, pp. 69–70, under the hypotheses in `PicardKernelComparison`.

Write $f:P\to Q$ for the map between unframed groups, $L=\ker f$ and $R$ for the stack kernel. Take any Chevalley ranks $(a,d)$ of $P$ and write $q:P^0\to B$ for the corresponding quotient, with smooth connected affine kernel $V$.

1. A homomorphism from a connected group over the field lands in the identity component. The proof `toNeutral` lifts through its open immersion by checking the topological range. If the source is also smooth affine and the target has proper identity component, the lifted map is trivial by `eq_one_of_smooth_connected_affine_of_proper`. In `factorAffine` this gives a factorization through the ordinary scheme kernel using its pullback square.
2. The inclusion $V\to P$ therefore factors through $L$, and by connectedness through $L^0$. Conversely $L^0\to P$ factors through $P^0$, and its composite with $q$ is trivial since $B$ is proper. This gives the reverse map $L^0\to V$. Both composites are identities by cancellation of the subgroup inclusions into $P$. This is `compareKernels`.
3. If $L$ is smooth of relative dimension $n$, its open identity component is smooth of the same dimension. Transport across the isomorphism and uniqueness of smooth relative dimension give $d=n$ in `affineRank_eq_of_affineKernel`. The étale forgetful homomorphism $R\to L$ likewise gives $R$ smooth of relative dimension $n$. It is nonempty by its unit, so its Krull dimension is $n$. This proves `PicardKernelComparison.hasGlobalDefect`.
4. Conversely, take any Chevalley ranks of the smooth group $P$ by `exists_chevalleyRanks`. Uniqueness of `HasGlobalDefect` identifies their affine rank with the given defect. `PicardKernelComparison.hasPicardAffineRank` packages the result using this presentation of the sheaf of classes.

The two compatibilities on families in `PicardKernelComparison` identify the homomorphisms geometrically. The dimension argument uses only the group morphisms and their stated geometric properties. In particular, it needs neither connectedness of $L$ nor surjectivity of $f$.
