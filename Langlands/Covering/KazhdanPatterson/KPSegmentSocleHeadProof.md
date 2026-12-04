# Socle and cosocle formulas for a segment

`kpSegmentSocleHead_of_coveredInputs` derives
`KPSegmentSocleHeadStatement` from the covered cuspidal geometric lemma,
matching Jordan–Hölder factors for associated inducing data, uniqueness
and quasicuspidality of the metaplectic tensor, the comparison of the
parabolic functors by root subset and block shape, and reversal of
the split opposite radical. Each of these enters as a hypothesis.

The determinant twists of the irreducible quasicuspidal base are
irreducible (`KPSegment.member_isIrreducible`) and quasicuspidal
(`KPSegment.member_quasicuspidal`). Their metaplectic tensor products are
cuspidal on the inducing covered Levi. Positive step gives an injective
sequence of block scalar eigenvalues in both orders of the segment.
Consequently, a Weyl lift that fixes the isomorphism class of either
tensor lies in the Levi. The covered cuspidal geometric lemma gives
self-Jacquet multiplicity one for each of the two inducing tensors.

The block reversal carries the determinant-power tensor to the tensor
with the reversed factor order and preserves the ambient central
character. Metaplectic tensor uniqueness identifies the transported
tensor with the given one. The induction comparison gives both the
matching composition factors and the quotient detection using the
opposite cell.

First adjunction detects irreducible subrepresentations. Exactness then
counts the source constituents through the two multiplicity-one tests.
The ascending and descending products have interchanged strong
endpoints, and both endpoints have multiplicity one in the ascending
product.

`kpSegmentSocleHead_of_jordanHolder` keeps only the Jordan–Hölder
hypothesis `KPLeviCuspidalJordanHolderStatement`. It supplies the other
inputs from the Library: `kpLeviCuspidalGeometricLemma`,
`kpMetaplecticTensorProduct`, `kpMetaplecticTensor_quasicuspidal`, the
shape comparisons `kpWholeLeviEquiv`, `kpShapeLeviEquiv`,
`kpNormalizedInductionShapeIso`, `kpNormalizedJacquetShapeIso` with
`isKPStandardCuspidal_of_shape`, and
`kpReverse_conj_mem_oppositeRadical_iff`.

`kpSegmentSocleHead` proves `KPSegmentSocleHeadStatement` by applying
`kpSegmentSocleHead_of_jordanHolder` to the Library theorem
`kpLeviCuspidalJordanHolder` (module `CoverCuspidalJordanHolderProof`).

See `kaplan-lapid-zou-2023-classification`, Proposition 7.2.
