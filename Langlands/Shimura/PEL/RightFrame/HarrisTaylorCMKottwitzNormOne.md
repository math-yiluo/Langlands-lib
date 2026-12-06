# The norm-one adelic realization of the Kottwitz quotient

For the rational similitude group scheme \(G\) of a Harris datum,
`kottwitzQuotientProjection` maps \(G(\mathbb A)\) to
\(G_1\times G(\mathbb A_f)\). It divides the real component by its
positive scale and preserves the finite component. Here \(G_1\) consists
of the real points with multiplier of absolute value one.

For a division datum, `kottwitzQuotientProjection_ker` identifies the
kernel with the canonical positive split centre. A kernel point has
trivial finite component and equals a positive scalar at infinity by
the real split-centre decomposition. For the other inclusion, the
scalar torus is a split component by `scalarTorus_isSplitComponent`.
Evaluating a positive adelic point of this torus at the identity
character of \(\mathbb G_m\) gives a positive real idele. Scalar
similitudes commute with coefficient change, so the resulting point of
\(G(\mathbb A)\) has the prescribed real scalar and trivial finite
component.

For connected reductive \(G\), `kottwitzNormOneEquiv` restricts the
projection to a continuous group isomorphism from
\(G(\mathbb A)^1\). Its inverse takes the norm-one component of the
natural section into \(G(\mathbb A)\), using
`intrinsicNormOneDecomposition`. The positive factor maps to the identity,
and the decomposition gives uniqueness of a lift in \(G(\mathbb A)^1\).
`adelicPointsContinuousEquiv_rational` identifies the images of the
rational points, giving `kottwitzNormOneQuotientHomeomorph` on the rational
left quotients. The compactness and discreteness results transport the
corresponding properties of the canonical quotient and its rational
subgroup.

This realizes the group in Kottwitz (1992), §4, equation (4.1), printed
p. 660, by the Library's adelic norm-one construction. The group
\(G_1\times G(\mathbb A_f)\) used in that realization is defined in
[HarrisKottwitzGeometricSide](../HarrisKottwitzGeometricSide.md).
