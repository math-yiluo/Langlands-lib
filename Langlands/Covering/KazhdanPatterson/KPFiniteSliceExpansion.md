# Finite-slice expansion by evaluation coordinates

The subgroup `kpPureArchimedeanSubgroup` is the kernel of the projection of
the cover to the finite adelic group. For a fixed positive-rank inducing
section of the prescribed right level, `kpFiniteSliceRepresentatives`
expresses each purely finite right slice \(a\mapsto f(ab)\) as a scalar
multiple of one of finitely many profiles \(a\mapsto f(at)\) on that subgroup.

`exists_kpFiniteSliceExpansion` chooses an independent subfamily spanning
these profiles and evaluation points whose profile matrix is invertible.
For every purely finite \(b\), `kpFiniteSliceCoefficients` recovers the
coordinates of \(a\mapsto f(ab)\) by applying the inverse profile matrix to
the values of \(f\) at the fixed archimedean evaluation points times \(b\).
The scalar-multiple description comes from `KPIntertwiningFiniteSlices`,
and the existence of the evaluation points follows from
`exists_profileMatrix_det_ne_zero`.

`continuous_kpFiniteSliceCoefficients` shows that, for continuous \(f\),
the coefficients are continuous functions on the cover. Each coordinate
is a finite linear combination of continuous right-slice evaluations
\(b\mapsto f(x_i b)\).
