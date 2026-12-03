# Scalar coordinates for the reduced-trace Fourier transform

`divisionZetaTraceCoordinate` expresses the Fourier transform used in the
global division zeta integral as the ordinary row Fourier transform. The
frequency at the coordinate indexed by the basis element `b_j` is the
reduced trace of `y b_j` after extending the trace to the adeles. The
coordinate formula uses the standard additive character and the row Haar
measure of covolume one.

Expanding the variable of integration in the scalar basis expresses
`Trd(y x)` as a dot product of the coordinates of `x` with that frequency
row. The additive measure in the global zeta transform is the pullback of
the row measure. These two identities give the equality of the Fourier
integrals. Evaluating the trace in any completion commutes with scalar
extension, as checked on pure tensors and sums. Consequently each local
component of the frequency row is computed from the corresponding local
tensor by the same trace formula. The agreement with `reducedTraceOf`
follows by checking the extended trace against the regular trace on the
scalar basis, then dividing by the degree over the characteristic-zero
completion.

The reduced-trace normalization is the one used by Weil, *Basic Number
Theory* (1973), Chapter XI, §§1–2, printed pp. 202–206.
