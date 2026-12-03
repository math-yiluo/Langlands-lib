# Hecke occurrence in a central character space of automorphic forms

The module defines `automorphicCharacterHeckeMultiplicity` at a finite level
\(U\). Its source for the Hecke Hom is the \(U\)-fixed subspace of the
complexification of the given finite representation. Its target is
`automorphicCharacterLevelCohomology` with the Hecke action induced by
finite-adelic translation of the actual automorphic forms. The target uses
a prescribed character \(\chi\) of the central group in the forms and
\(\chi^{-1}\) in the coefficient representation.

`exists_nontrivial_automorphicCharacterHeckeMultiplicity_of_invariantComplements`
starts with `IsCohomologicalAutomorphicFinitePart` and a nonzero vector fixed
at \(U\). It assumes `automorphicCharacterLevelHasInvariantComplements` for
each central character. This means that every subspace stable under the two
archimedean actions on the fixed forms has a complement stable under those
actions.

The irreducible archimedean module determines \(\chi\) by `centralCharacter`.
The tensor embedding takes values in `automorphicCharacterForms` for that
character. The chosen nonzero finite vector stays nonzero and fixed after
extension to \(\mathbb C\). Evaluating the tensor embedding on that vector
therefore injects the archimedean module into the forms at level \(U\).
An invariant complement to this injection's image gives an intertwining
retraction by projection onto the image. Surjectivity of
`tensorCohomologyCharacterMap` gives a nonzero source cohomology class
with the inverse character in the coefficient factor. Applying the
fixed-level cohomology evaluation to the retraction and such a class
proves nontriviality of the Hecke multiplicity for the selected character.
