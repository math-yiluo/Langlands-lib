# The logarithmic derivative ideal commutes with localization

Module `Hironaka.Scheme.IdealSheaf.Derivative.LogarithmicLocalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let B be a localization of a k-algebra A at a submonoid M. The lemma `Ideal.map_logDerivative_le` extends each logarithmic derivation to B by the quotient rule. It still preserves the extended logarithmic ideal because the values on generators belong to it, as in `Derivation.PreservesIdeal.map_of_forall`.

If the module of Kähler differentials of A over k is finitely presented and the logarithmic ideal J is finitely generated, `Ideal.logDerivative_map` gives the reverse inclusion as well. Finite presentation lets a localized derivation be represented on A after multiplication by a denominator. A further common denominator chosen over a finite generating set of J makes the representative preserve J (`exists_smul_preservesIdeal`). These factors are units in B, so the resulting logarithmic derivative ideals agree. The differentiated ideal I need not be finitely generated. The theorem `Ideal.logDerivativeIter_map` iterates the identity.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/LogarithmicLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
