# The central action determined by an elliptic Cartan numerator

`rhoCoverCentralCharacter` restricts a character of the ρ-cover to the
central Cartan subgroup by evaluating it on the canonical lifts \((z,1)\).

`action_centralCartan_of_identityComponentCartanFormula` computes the action
of these central elements when they lie in the identity component of the
zero group. The representation on this component is irreducible and unitary.
Its regular character is assumed to have the prescribed identity-component
alternant as its local Weyl numerator, up to a nonzero scalar, on the cover
above the intersection of the Cartan with that component.

The unitary commutant theorem makes the action of a central element scalar.
At a regular point where the local alternant is nonzero, regular-character
translation multiplies the numerator by this scalar. The central lift
leaves the Weyl denominator unchanged and is fixed by Weyl transport, so
the local formula multiplies the same numerator by the seed's value on the
lift. Cancelling the numerator identifies the two scalars. The nonvanishing
point comes from `exists_identityComponentCartanAlternant_ne_zero`, using
the absence of a negative-signature Weyl stabilizer.
