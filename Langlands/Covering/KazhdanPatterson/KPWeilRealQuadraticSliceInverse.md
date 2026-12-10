# Opposite real quarter turns in the quadratic Weil cover

`KPWeilRealQuadraticSliceInverseStatement` concerns an adjacent root at a
real place of the quadratic adelic cover constructed with the Weil
Hilbert symbol. It assumes the formula for the local Steinberg defects,
the covering-map property of the adelic projection, and a faithful
coefficient character. It gives simultaneous lifts of the real rotation
and upper root curves. The rotation starts at the identity and its full
turn is the central coefficient corresponding to \(-1\).

For two smooth genuine flat sections satisfying the induced law and the
root-power character law, suppose the evaluation point has orthogonal
real component. Each holomorphic parameter curve must realize the real
root exponent \(u\) for the corresponding inducing character. Then the
signed quarter turns \(+\pi/2\) and \(-\pi/2\) give local normalized
continuations \(N\) and \(N'\) on the rotation slice. The normalized input
families have their base-point heights removed. If the restriction of
\(N(u)\) to the slice equals the second section there, then
\(N'(-u)\) at the base point equals twice the first section at that point,
for \(-1/2<\operatorname{Re}u<1/2\).

The proof takes the lifts from `kpAdelicRealAngleChart` and uses
`kpRealRotationMonodromy` and `realRotationMonodromy_coefficient` to
identify the genuine action of a full turn. The two quarter turns
project to the adjacent permutation followed by diagonal signs in the
second and first columns, respectively. These projections are the
monomial hypotheses of `kpRealQuadraticPlaceNormalization`. Its two
continuations fit `kpRealQuadraticFlatSliceInverse`, which applies the
opposite-shift identity on the double rotation circle to the genuine
amplitudes.
