# Compact averages on the Harish-Chandra module

`CompactCompression.wordCompression` factors the average with a left-finite
continuous weight on the maximal compact subgroup through its range. Here the
representation is admissible on a Hilbert space and the subgroup carries
probability Haar measure. This construction realizes the algebraic notion
`GKModule.WordCompression` for use with Hilbert space traces.

The range is finite dimensional by `finite_average`. Its vectors are
compact-finite by the matrix type of the weight, hence smooth by admissibility.
This gives the inclusion of the range in the Harish-Chandra module.

To interpolate the average on a finite-dimensional subspace, put all its basis
vectors in one tuple. The span of the simultaneous compact orbit lies in the
product of the individual orbit spans, so is finite dimensional and closed.
The quotient map annihilates the weighted orbit integral. Thus the averaged
tuple belongs to the orbit span, which is contained in the image of evaluation
of word polynomials on the tuple. Coordinate projections commute with the
integral, so the resulting polynomial works on each basis vector and therefore
on the whole subspace.

`CompactCompression.exists_average_eq_self` gives a left-finite weight fixing
any one Harish-Chandra vector in a Hausdorff group. As the weight varies over
the subspace of finite weights, its averages on this vector form a subspace of
the finite-dimensional orbit span. This subspace is closed and contains a
sequence converging to the original vector by `exists_finiteWeights_chartTail`.
The argument does not require the average to be idempotent.
