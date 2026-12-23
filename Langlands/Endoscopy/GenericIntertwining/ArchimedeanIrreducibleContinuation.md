# Meromorphic continuation for irreducible unitary inducing data

`WeylLift.continuationOfIrreducible` constructs `w.Continuation σ μ` for
an irreducible unitary Hilbert representation of the source zero Levi.
The integral uses the Borel quotient `w.domain`, a measure finite on
compact sets satisfying `w.MeasureLaw`, and `w.HasOppositeRepresentatives`.
The latter requires a representative of each class whose conjugated
inverse belongs to the opposite source radical. The measure law specifies
right invariance and the change of measure under the target Levi.

The construction gives meromorphic continuation in the entire complex
split parameter of the unnormalized operator of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.7 and Appendix A.6. On the initial open region the numerator at level
zero realizes the quotient integral. Each level has a continuous
intertwining numerator on smooth sections, regular on flat Hilbert tests,
with compatible fractions on the increasing open regions of
`ArchimedeanWeylContinuation`. The smooth scalar tests of
`ArchimedeanWeylSmooth` apply to this continuation.

The proof supplies both inputs of `continuationOfSmoothCasimirs`.
For the source they follow directly from `exists_monic_smoothTraceCasimir`.
For the target, irreducibility transports by surjectivity of the Levi
isomorphism. `momentLeviAction` restricts left translation of determinant
coefficients to the target zero Levi. Its continuous coefficients and
derivatives follow from `IsTranslationSpace.continuous_op_apply`,
`IsTranslationSpace.hasDerivAt_op` and compatibility of the subgroup
exponential. Differentiating the conjugation identity for exponentials
against every linear functional gives covariance of that derivative.
Thus `exists_monic_smoothHomCasimir` gives the second polynomial separately
for each moment space. Both polynomials are independent of the split
parameter.
