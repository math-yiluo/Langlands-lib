# Bidual symmetry on Verschiebung torsion

Let $k$ be an algebraically closed perfect field of characteristic $p$. Given primitive affine point reconstruction, `seriesPoints` constructs the comparison points over $k$ from the evaluations in `CartierSeriesComparison`. Uniqueness of reconstruction detects the norm identity on primitive covectors, where it follows from `seriesEval_norm`. The roots for the normalizing operations can be taken in $k$.

Write $B_T$ for the resulting map from the Witt covector dual of $M(T)$ to $M(T^D)$ and $b_T$ for `primitiveBidual`. For functionals $u$ on $M(T)$ and $v$ on $M(T^D)$ killed by the same iterate of dual Verschiebung, `seriesComparison_bidual` proves
$$u(b_T(B_{T^D}v))=v(B_Tu).$$
Indeed $B$ and $b$ commute with Verschiebung. Thus in each series expansion both indices are bounded by the exponent of the killing iterate. The transposition identity `CartierSeries.point_transpose` applies to these two expansions, and its diagonal entries give every coefficient of the asserted equality by `entry_self`.
