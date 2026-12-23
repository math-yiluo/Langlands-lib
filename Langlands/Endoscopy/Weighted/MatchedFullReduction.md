# Matched pinnings with all root coordinates

`MatchedPinning.FullReduction` gives a conditional comparison for
Waldspurger §5.4, pp. 154–155, using the pairing in
Mœglin–Waldspurger I.6.3(13). It uses the [first reduction](DiagramReduction.md)
on the parameter support and then a second enlargement on the remaining
roots. The inputs include the norm characters, their dual data, the Weil
lift, signed denominators, the pairings and their naturality squares,
and a [specialization](WeylSpecialization.md) of a Weyl model.
`Represents` specifies the two boundary corrections for the explicit
[geometric point](DiagramFullPoint.md) and [dual parameter](DiagramFullParameter.md).
These data must be supplied for each pinning being compared.

`relative` computes the relative constant as the inverse reference value.
The point of the relative cycle is the original point times one, so it
has the required norm values. The first reduction expresses the
constant, including its type three correction, as the inverse pairing
of the reduced cycles. Both cycles lift through the second enlargement.
By the two naturality squares and invariance under boundaries, the
[point lift pairing identity](WeylEnlargement.md) identifies their pairing
with the pairing of the explicit representatives. The specialization
and the boundary equations now give the reference value.

`compare` applies this computation to two pinnings with the same
bundled model. Given [unramified data](UnramifiedPinning.md) for the
reference pinning, `normalized` gives relative constant one for the
other pinning. With the restriction of the character identified and
both evaluation points in the specified extension cosets,
`multiplier_one` gives the same value for the absolute multiplier.
