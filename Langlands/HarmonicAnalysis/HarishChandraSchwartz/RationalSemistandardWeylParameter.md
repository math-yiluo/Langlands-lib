# Actual unitary parameters for the two Levi presentations

The dynamic common Levi and the intrinsic semistandard Levi represent the
same subgroup functor. Their representing scheme isomorphism commutes with
both inclusions into the ambient group. The induced transport
`dynamicCharacterEquiv` uses the actual rational norm-character families and
the point homeomorphism of the intrinsic Levi. `dynamicCharacterEquiv_apply`
identifies evaluation in the two presentations by comparing ambient point
values under the inclusions.

Pulling the intrinsic circle coordinates back through
`dynamicCharacterEquiv` gives Laurent coordinates on the dynamic parameter
group. The proof reads each dynamic point as an intrinsic Levi point and
uses the Laurent formula for evaluation there. For a compact Weyl lift the
two parameter transports commute with conjugation because both pull back
by inverse conjugation on the literal Levi. This gives
`dynamicSourceParameter_character` in the source circle coordinates and
`dynamicSourceParameter_conjugate` in the target circle coordinates.
`eq_dynamicSourceParameter` uses the source evaluation formula to identify
any dynamic parameter with the same character on the common Levi.

These identifications use the Levi character pullback underlying
Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
I.1 and V.3. The construction follows from uniqueness of the representing
Levi and the pointwise character transport.
