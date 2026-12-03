# Transport of the canonical adelic L² action along a group-scheme isomorphism

Let `e : G ≅ H` be an isomorphism of affine group schemes locally of finite
type over a number field `F`. The induced adelic isomorphism sends the
canonical rational subgroup `A_G G(F)` onto `A_H H(F)`. The two inclusions
follow from `map_mem_canonicalRationalSubgroup` applied to `e` and its inverse.
`canonicalQuotientIso` passes to the measurable equivalence of the two left
quotients. On coset representatives, multiplication on the right commutes
with this equivalence.

The pushforward of the canonical measure on `[G]` is a strictly positive
multiple of the canonical measure on `[H]` by `map_canonicalMeasure`.
`canonicalL2Iso` applies `Langlands.NormalizedL2Pullback.isometryEquiv` to this
measure identity. It takes an `L²` class on `[H]` to its pullback on `[G]`
scaled by the inverse square root of the measure factor.

`canonicalL2Iso_rightAction` proves equivariance for the canonical right
regular actions under `IsConnectedReductive G`, `IsConnectedReductive H`
and `CentralSplitTorusCharacterStatement.{0}`. The positive scalar
pushforward law lets the quotient equivalence pull back null sets.
Under these hypotheses, `canonicalMeasure_rightInvariant` gives measure
preservation by right translations on both quotients. These facts allow
composition of the almost-everywhere formulas for normalized pullback
and right translation. The identity on coset representatives then gives
equality of the resulting `L²` classes.
This transport applies in particular to split cases of the comparison of the
unit group of a central simple algebra with a general linear group.
