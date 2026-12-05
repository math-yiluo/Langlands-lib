# Archimedean unitary curves in the similitude group

Let \(D\) be central simple unitary data of rank \(n\) for a CM
extension \(F/E\), with Harris signature charts \(C\). The homomorphism
`unitaryInfiniteAdelic` takes the charted real unitary group to the
infinite adelic points of the rational unitary group. It first inverts
the unitary archimedean chart at the real place of \(\mathbb Q\) and
then transports coefficients to the infinite adele ring of \(\mathbb Q\).
Inclusion into the full adelic group agrees with
`unitaryArchimedeanAdelic`. This follows by evaluating at the unique
infinite place and at each finite place, where both maps have value one.

After inclusion into the similitude group, the infinite adelic point
corresponds to the matrix unitary inclusion under the real similitude
chart. The proof uses naturality of the affine point maps and of the
unitary inclusion under each coefficient change. The coefficient maps to
and from \(\mathbb R\) cancel under the real chart.

For a smooth rational similitude group scheme, equip its infinite
adelic points with the completion-coordinate manifold structure. The
theorem `hasDerivAt_orbit_unitaryInfiniteAdelic` applies to a
representation of these points by bounded complex-linear operators and
to a smooth vector in a complex normed space. For any curve satisfying
`IsHarrisUnitaryTangent` with tangent \(X\), it produces a real similitude
Lie vector \(Y\) whose image under the complex Lie chart is the unitary
Lie inclusion of \(X\). The orbit along the included curve has real
derivative equal to the Lie derivative at `adelicLieVector` of \(Y\).

The skew adjointness of the unitary tangent puts its image in the Harris
real form and gives \(Y\) by `complexLieChartEquiv_image_realForm`.
Differentiation in the matrix realization identifies the proposed
velocity by `realizationTangent_adelicLieVector`. The derivative of the
matrix realization is injective at the identity. Its domain is
finite-dimensional, so this derivative is a topological embedding.
In an extended chart the rule
`HasFDerivAt.of_comp_of_isEmbedding` then recovers the derivative of
the curve from that of the matrix image. The chain rule for the smooth
orbit gives the stated Lie derivative.
