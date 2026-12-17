# Simple coroot matching in compatible chambers

In §6.3 of *À propos du lemme fondamental pondéré tordu*, pp. 170–171,
Waldspurger uses simple coroot bases adapted to the two Levis. His
$j_*$ pairs the simple coroots up to positive rational factors. He then
indexes the factors by Galois orbits and distinguishes those orbits
lying in the Levis. The following is a criterion for this step in the
notation of [CorootOrbit](../Nonstandard/CorootOrbit.md).

For a `LeviPair` with a `CommonAction` of a finite group, transport the
first cocharacter space by $j_*$ (`ψ.push`). `StandardCorootPair` asks for
two rational linear forms on the second space.

* The first is strictly positive on both transported and second simple
  coroots. This specifies compatible signs for the simple lines in
  `Isogeny.simpleCoroots`.
* The second is nonnegative on both sets of simple coroots. In each
  **whole** coroot system its zero set consists precisely of the Levi
  coroots. This describes the common face giving standard Levis.

`StandardCorootMatchingStatement` asserts the existence of a finite
label type in the universe of the first root indices and a
`SimpleCorootMatching` under these hypotheses. Equality of the sets of
simple lines and linear independence give the simple bijection. Positivity
fixes the sign of the scale and compatibility of the action transports
it unchanged around each orbit. The face condition accounts for integral
generation inside the Levis. Indeed a coroot or its negative is a sum
of simple coroots with nonnegative integral coefficients, so vanishing
of the second form forces every summand to lie in the face.

The criterion is derived from the chamber and Levi conditions. It does
not choose the compatible Borel pairs for a given geometric datum.
The assertion concerns matching and has no index normalization.

Source `waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§6.3 p. 170 after (20) and p. 171 from the simple orbit decompositions
through the equality of the scales on each orbit.
