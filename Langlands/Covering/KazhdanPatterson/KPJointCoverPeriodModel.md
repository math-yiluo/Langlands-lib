# A common quotient realization of covering periods

`KPTraceCoverData.CoverPeriodModel` packages a compatible measure on the
rational quotient of the cover modulo positive scalars and a unitary map
from its $L^2$ space to the given automorphic $L^2$ space. The map
intertwines every right translation. `exists_coverPeriodModel` obtains
these data from `exists_kpSplitCentreQuotient_intertwiner` for a nonzero
finite invariant automorphic measure and a two-sided Haar measure on the
cover modulo positive scalars. The choice works for every test at once.

`CoverPeriodModel.convolution` moves the inverse unitary through the
Bochner integral of a compactly supported continuous test times the right
action. Intertwining identifies the transported operator with
`kpQuotientConvolution`. Its continuous diagonal is therefore the geometric
diagonal by `kpQuotientConvolution.diagonal`.

With the measure normalized by `ProjectionMeasure` for the transported
norm-one Haar measure, `CoverPeriodModel.integral` applies
`coveringPeriod_eq_preimage`. It allows an arbitrary complex scalar and
any continuous diagonal of the scaled transported operator. Full support of
the compatible quotient measure gives pointwise uniqueness of that diagonal
by `HasContinuousDiagonal.unique`. The formula thus applies to a diagonal
computed separately using a product of smoothing operators.
