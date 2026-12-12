# The complete affine-invariant metric on the positive cone

`PositiveMatrix.metricSpace` takes the distance between $A$ and $B$ to be
$\|\log(A^{-1/2}BA^{-1/2})\|_F$. After sending $A$ to the identity by
congruence, the triangle inequality follows from the Frobenius triangle
inequality and the bound on logarithm differences in
`PositiveMatrix.norm_log_sub_le_logDistance`. That bound also gives
separation, since the logarithm is injective on the positive cone.
`PositiveMatrix.isometry_congr` proves that every invertible matrix acts
isometrically by congruence. `PositiveMatrix.dist_segment` gives the
distance along the positive-power segment as $|t-s|d(A,B)$.

`PositiveMatrix.isNonpositivelyCurved` proves the semi-parallelogram law
using the segment point at $1/2$. A congruence sends that midpoint to the
identity and the endpoints to $C^{-1/2}$ and $C^{1/2}$ with
$C=A^{-1/2}BA^{-1/2}$. The logarithm comparison bounds the two squared
endpoint distances from below by squared Frobenius distances to
$-\tfrac12\log C$ and $\tfrac12\log C$. The Frobenius parallelogram identity
gives the required inequality.

For `PositiveMatrix.completeSpace`, a metric Cauchy sequence has Cauchy
logarithms in the Frobenius norm. Self-adjoint matrices form a closed set,
so exponentiating the limit gives a positive definite matrix. Continuity
of the logarithm at the identity, applied after normalization by this
limit, turns matrix convergence into convergence for the metric.
`PositiveMatrix.isEmbedding_matrix` identifies the metric topology with the
topology induced by the matrix inclusion.

The distance and segment formulas are those of Maher Moakher,
*A Differential Geometric Approach to the Geometric Mean of Symmetric
Positive-Definite Matrices*, SIAM J. Matrix Anal. Appl. 26 (2005), 735–747,
§2.3, printed pp. 738–739. [Published paper](https://doi.org/10.1137/S0895479803436937)
