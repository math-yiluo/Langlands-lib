# The order-basis test on the generic fibre

`HarrisKottwitzPrimeLocalTuple.genericDeterminantCondition_iff` compares the
Lie determinant of a prime-local order action with the normalized rational
Harris Lie determinant on the same abelian scheme. The rational algebra
action must extend the order action through `endPToEnd0`. The comparison
uses the conjugated CM structure map and applies on every finite Lie chart
and every smaller open.

On the order basis, `liePSectionDeterminant_eq_rational` identifies the two
actions on Lie sections. The reference polynomials agree by
`genericSectionDeterminant_eq_rational`. To test any finite family in the
rational algebra, the proof writes its entries in `Dat.ratBasis` and clears
one denominator per entry. Integer linear substitution gives the
determinant identity for the resulting family. Each denominator is a unit
on the generic test scheme, so diagonal rescaling is injective and gives
the desired determinant identity. The full-algebra criterion then gives
the published normalized reflex-field condition.

This is the change-of-family argument for the determinant in Kottwitz,
*Points on some Shimura varieties over finite fields*, §5, pp. 389–390.
