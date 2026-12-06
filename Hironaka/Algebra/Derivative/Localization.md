# The derivative of an ideal commutes with localization

Module `Hironaka.Algebra.Derivative.Localization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a tower k → A → B of commutative algebras with B a localization of A at M, `Derivation.localizationAlgEquiv` identifies the canonical localization with B as a k-algebra. Conjugating the fraction-rule extension along this equivalence gives `Derivation.extendToLocalization`, which agrees with the original derivation on the image of A.

Extension of derivations gives D(J)B ⊆ D(JB) for any ideal J (`Ideal.derivative_map_le`). If the module Ω₍A/k₎ of Kähler differentials is finitely presented, `Ideal.exists_derivation_smul_eq` clears the denominators of a restricted derivation: for every δ′ on B there are δ on A and s ∈ M with δ(a) mapping to sδ′(a) on the image of A. This follows by lifting the associated functional on Ω₍A/k₎ after multiplying by a denominator. The image of s is a unit, so derivatives of the generators of JB lie in D(J)B; Leibniz extends this to all of JB. Thus `Ideal.derivative_map` proves equality under finite presentation.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Derivative/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
