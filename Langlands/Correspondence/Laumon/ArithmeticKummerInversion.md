# Arithmetic Kummer lines under inversion

Laumon (1987), Remarque (1.1.3.7), printed p. 140, constructs the Kummer
line by the character projector for the power cover and evaluates it on
a map to `𝔾_m` by pullback. Proposition (2.5.3.1), printed pp. 165–167,
uses the reciprocal coordinate at infinity, in particular on p. 166.
This coordinate change inverts the character.

`kummerCoverInvIso` applies inversion to the tautological root of a unit.
The root and base identities verify that inversion twice is the identity.
The isomorphism sends the translation indexed by `c` to the translation
indexed by `-c`. In `condensedKummerLine_reciprocalIso`, cover conjugacy gives
a commutative square of the averaging projectors. Reindexing the sum by
negation turns the transported projector into the inverse-character
projector. Taking images gives an isomorphism over the original scheme.
This calculation applies to a global unit, a positive integer `n`, and
any global section `ζ` with `ζ^n = 1`. The projector images can vanish
under these hypotheses.

`kummerLineInversionIso` is the derived comparison over a finite field
`k` containing a chosen primitive `n`-th root of unity. It applies for
prime `ℓ` and any character of `ℤ/n` with values in `PadicAlgCl ℓ`,
including the trivial character. Inversion on `𝔾_m` preserves constants
and pulls back the coordinate to its reciprocal. Derived pullback and
the isomorphism of character images identify the resulting degree-zero
Kummer complex with the degree-zero complex of the inverse character.
