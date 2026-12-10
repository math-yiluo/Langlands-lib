# The quadratic real Tate normalization on a rotation slice

For a real root power character of a degree-two cover, the real Tate parity
is zero. With \(d\) denoting the real character data, set
\(u=d.\mathrm{exponent}/2+\nu_i-\nu_j\).
`kpRealQuadraticRootTateDenominator` gives the reciprocal local factor at
\(s+2(\nu_i-\nu_j)\) as \(D_{\mathbb R}(s+2u)\), where
\(D_{\mathbb R}=\Gamma_{\mathbb R}^{-1}\).

Given a lift of a signed swap at the real place,
`kpRealQuadraticPlaceNormalization` uses
`kpRealPlaceSimpleNormalization` at every evaluation point on the slice.
The lift of the upper root in the slice and the real place root lift
agree by compatibility with the same adelic unipotent splitting.

The proof pulls the scalar continuation back along a holomorphic
parameter curve realizing \(u\). It divides by the nonzero entire
height character at the base point of the slice. The two evaluations of
the Tate denominator, at \(s=0\) and \(s=1\), identify the resulting
integral equation with the defining equation of
`IsKPRealRotationLocalNormalization`. Its holomorphy follows from the
one-place continuation on \(2\operatorname{Re}(u)>-1\).
