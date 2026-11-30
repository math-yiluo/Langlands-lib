# Parabolic induction and the smooth fixed completion

The Hom calculation following VI.9.7 in David Renard, *Représentations des
groupes réductifs p-adiques*, French version dated 9 July 2026, identifies
maps out of normalized parabolic induction with maps into a half-modulus
twist of the unipotent-fixed completion. The calculation and its explanation
are on printed p. 206 (PDF p. 212). This module constructs that portion of
the adjunction on smooth complex representations.

Let \(G\) be Hausdorff, locally compact and nonarchimedean, and let
\(P=M\ltimes U\) be a closed subgroup with continuous projection to \(M\).
Choose left Haar measures on \(G\) and \(P\).
`compactModularInductionLeviCompletionAdjunction` composes smooth Levi
inflation with compact induction twisted by the relative modular character.
Its right adjoint takes the \(M\)-smooth vectors in the \(U\)-fixed subspace
of the ambient compact-open completion. The construction composes the smooth
inflation–invariants adjunction with the compact induction–completion
adjunction and transports the resulting right adjoint along
`smoothLeviCompletionInvariantsIso`.

`normalizedInductionCompletionAdjunction` uses compactness of \(P\backslash
G\), closedness and unimodularity of \(U\), and two modular character
equalities. The ambient modular character is trivial. The parabolic modular
character in Mathlib's right-pushforward convention equals the
conjugation modulus of \(U\) restricted to \(P\). Write \(\chi_P\) and
\(\chi_M\) for the `HaarModulus.closedHalfCharacter` on \(P\) and on \(M\).
These are the positive square roots in the conjugation-modulus convention,
so \(\chi_M\) is the book's \(\delta_P^{-1/2}\) on \(M\). The relative
modular factor on \(P\) is \(\chi_P^2\), and \(\chi_P\) is inflated from
\(\chi_M\). The inverse Levi twist therefore combines with the relative
factor to give the normalized induction covariance \(\chi_P\).

The construction precomposes the relative compact induction adjunction
with the character-twist equivalence in the inverse direction. On the left,
`compactSmoothIso` uses compactness of the quotient to pass to smooth induced
functions, and `smoothInducedEquiv` identifies the two covariance actions
by the identity on values. On the right, the smooth \(U\)-fixed completion
is twisted by \(\chi_M\). This is the adjunction before the replacement of
the fixed completion by the opposite Jacquet representation in the book's
Hom calculation.
