# Short rational vectors on graphs of symmetric frequencies

Fix a finite-dimensional rational algebra $B$ and a compact additive subgroup $U$ of its finite adelic scalar extension. The set `graphBox U R` contains the nonzero rational vectors with finite component in $U$ and real norm at most $R$. Finiteness follows from discreteness of rational vectors in adelic space. Excluding the nonzero vectors in the unit box from a neighborhood of the origin gives a positive separation scale $δ$ in `exists_graph_gap`.

The predicate `HasShortGraphVector` asks for a point $(x,xt)$ with both coordinates in the box, where $t$ is a symmetric unit. These points control the frequency count for estimates of Hermitian phase integrals.

Assume every nonzero element of $B$ is a unit and the involution is of the second kind. Write $n$ for the real dimension of the skew subspace. For $r≥1$, `card_shortGraphVectors_le` bounds the size of any finite set of such frequencies at radius $δr^3$ by

$$ (3^{4n}+3^{3n}) r^{8n}. $$

Choose one point on each graph. Its first coordinate is invertible, so the pair determines the frequency. For a fixed $x$, the second coordinate lies in the translate by left multiplication of the rational symmetric subspace. Its scalar extension has dimension at most $n$ by the symmetric and skew dimension comparison in `HermitianFrameComparison`. On nonzero points this incidence is symmetric since inversion preserves symmetric units. Two distinct second coordinates at distance less than $δr$ have nonzero difference in the same subspace and in the smaller box. The incidence estimate of `HermitianHeightPacking` now applies in ambient dimension $2n$.
