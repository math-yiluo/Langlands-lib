# The automorphic operator for a covering tensor

`kpTraceTensorOperator` records the integral action of a function $F$ on the
split quotient, trace class, and the range conditions needed for spectral
expansion. The range lies in the discrete part and in the genuine and central
eigenspaces for the two specified characters. Left symmetries of a second
function $U$ fix the range. In the application $U$ is the original split
average and $F$ is its central cutoff average.

`kpTraceTensorFactors.exists_operator` constructs this operator and gives
`kpTraceOperatorTrace` with its trace on the compatible quotient used in the
trace formula. The hypotheses include local constancy at all finite places,
a supercuspidal component identified by a topological group isomorphism over
the matrix group, and `kpTraceArchConvolution`. The central test must have
the given original split average and its character must pull back to the
specified adelic central character. The automorphic quotient measure is
finite, right invariant and nonzero.

The proof combines `exists_kpTraceCoverOperator` with the factorization in
`kpTraceTensorFactors.supercuspTensor` and the trace-class and discrete-image
conclusions of `kpTraceSupercuspTensor.traceClass`.

For the measure hypotheses, `kpTrace_linear_rightHaar` uses the modular
character argument of `Archimedean.isMulRightInvariant_archimedeanGL` in
`TransposeHaar` with general topological field data sufficient for the matrix
group. Right translation by a scalar equals left translation, so the modular
character is trivial on scalars. The algebraic result
`RankinSelberg.GeneralLinearUnimodularity.character_eq_one` makes it trivial
everywhere. `kpTrace_local_cover_Haar` transfers this result across each
open projection with finite kernel and deduces inversion invariance and
sigma finiteness using the local topology from `KPTraceTensorTopology`.
