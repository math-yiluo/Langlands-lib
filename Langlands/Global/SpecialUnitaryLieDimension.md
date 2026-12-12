# Dimension of the rational special unitary Lie space

For a finite-dimensional simple \(\mathbb Q\)-algebra \(B\) with center \(E\)
and second-kind involution \(\sigma\), let \(F=E^\sigma\). The theorem
`finrank_rationalSpecialUnitaryLie` gives the rational dimension of the skew
reduced-trace-zero space as \([F:\mathbb Q](\dim_E B-1)\).

The proof uses the trace-orthogonal complement of the center from
`SimilitudeCentralLieSplitting`. The involution preserves this complement.
The two projections \((x-\sigma(x))/2\) and \((x+\sigma(x))/2\) decompose it
into the special unitary Lie space and `rationalSymmetricTraceZero`, the fixed
subspace of the complement. A central element \(z\) moved by \(\sigma\)
gives the invertible skew scalar \(z-\sigma(z)\). Multiplication by this
scalar gives injections in both directions between the two summands, so their
dimensions are equal. The trace complement has rational dimension
\([E:\mathbb Q](\dim_E B-1)\) by the complement formula and the tower law.
The second-kind condition gives \([E:F]=2\).
