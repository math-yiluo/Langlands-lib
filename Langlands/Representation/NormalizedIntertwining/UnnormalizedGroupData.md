# Group data for the block intertwining integral

Let \(P=MU\) be the standard parabolic for a block shape \(B\), and let
\(P'=w_\sigma^{-1}P_{\sigma B}w_\sigma\). The module identifies the Levi of
\(P'\) with the same block diagonal subgroup \(M\), and its radical with
`targetRadical F B σ`. The signed permutation \(w_\sigma\) belongs to the
maximal compact subgroup \(K=\mathrm{GL}_N(\mathcal O_F)\).

`exists_parabolic_mul_compactOpen` uses upper triangular Iwasawa decomposition
and containment of the upper triangular group in \(P\).
`exists_targetParabolic_mul_compactOpen` transfers that factorization by the
integral Weyl representative. The module also supplies closedness, continuity
of both Levi projections, and unimodularity of the radicals. For the latter,
the source radical is a union of compact subgroups, and conjugation transfers
this property to the target radical.

These are the matrix-group inputs to the standard integral for the two
parabolics with common Levi. See [the quotient measure](UnnormalizedQuotientMeasure.md)
and [the statement](UnnormalizedExistence.md).
