# Compact degrees and determinant characters at the two chambers

In the comparison of real and θ-stable induction in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Definition 6.6.11
and Lemma 6.6.12 on pp. 418–419 and Theorem 6.6.15 on pp. 420–421,
the two presentations use different parabolic subalgebras. This module
derives their compact degrees and character twists in the chamber model
from `VoganCuspidalRoots`, `VoganCompactCrossing` and the formulas for
`mixedCharacter` and `cuspidalCharacter`.

Let the split part of the real parabolic pair equal the ambient split
Lie algebra of the Cartan. The involution θ preserves compact degree and
negates split degree. A root can contribute to the compact intersection
only if both it and its θ-image occur in the chamber. In the split-first
order this forces zero split degree, leaving just the positive imaginary
roots. In the compact-first order the tie at zero compact degree cannot
contribute, leaving the compact part of the θ-stable nilradical. The
reverse containments follow from inclusion of the corresponding roots.

For a cuspidal presentation, the zero-Levi inclusion maps the Borel
nilradical onto the positive imaginary root sum and reflects membership
in the compact Lie algebra. Its restriction gives `compactNilEquiv` onto
the compact part of the split-first root sum. For the compact-first order
the compact spaces agree in the ambient Lie algebra. Taking complex
dimensions gives `splitFirst_degree` and `compactFirst_degree`.

Both identifications intertwine the adjoint actions of the corresponding
compact groups via `compactCartanEquiv`. Conjugation preserves determinant,
so `splitFirst_character` identifies the cuspidal character with the
split-first polarization character. For θ-stable data on the aligned
pair, `compactFirst_character` gives the analogous identity for the mixed
character. These identities concern the actions on the inducing lines.
