# Reduction of covering test factorization to infinity

`kpTraceSmoothAt` is the single-place condition from `kpTraceSmoothFactors`.
`kpTraceInputAt` adds continuity, compact support and the inverse coefficient
character transformation law. `kpTraceArchConvolution` asks for a factorization
of each infinite component, up to a nonzero complex scalar, as a convolution
of two such inputs for the given local measure.

`kpTraceTensorFactors.supercuspTensor` supplies the hypotheses packaged in
`kpTraceSupercuspTensor` using this archimedean factorization, local constancy
at the finite places and the identification of one finite component with a
supercuspidal test. This is an internal reduction for the covering trace-class
criterion in `KPTraceTensorTraceClass`.

At a finite place the right input is the original test. If the original test
is a level unit for the lifted level, it is left invariant by that level by
centrality, so it serves also as the left input. This happens at almost all
places. At the other finite places `exists_kpTraceAdaptedUnit` supplies a
left input. The topology used there follows from the local projection. In
particular a connected component projects to one point of the totally
disconnected matrix group, so it is finite and discrete and hence a singleton.
In either case `kpTraceLevelUnit.convolution` gives the required scalar
multiple and the supercuspidal factor stays unchanged on the right.

At infinity use the two factors in the hypothesis. Both families agree with
the original family away from finitely many places and hence retain the
normalization and support conditions of the restricted product. Apply
`kpTraceTensorFactors.coverTest` to both families. No convolution condition
is imposed on the linear family, which is retained throughout.
