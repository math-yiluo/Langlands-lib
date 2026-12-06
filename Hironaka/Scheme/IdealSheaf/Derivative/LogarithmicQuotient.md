# Restriction of the logarithmic derivative ideal to the hypersurface

Module `Hironaka.Scheme.IdealSheaf.Derivative.LogarithmicQuotient`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a surjective k-algebra map ψ : A → B, `Derivation.descendOfSurjective` descends any derivation of A preserving ker ψ, by passing to the quotient and transporting across its isomorphism with B. If the module of Kähler differentials of A over k is projective, `Derivation.exists_preservesIdeal_ker_of_surjective` lifts every derivation of B in the opposite direction: lift the associated A-linear functional through A → B and use its compatibility with ψ to check kernel preservation.

The two directions give `Ideal.logDerivative_map_of_surjective`: the image of the logarithmic derivative of I along ker ψ is the ordinary derivative of the image of I. The iterate theorem `Ideal.logDerivativeIter_map_of_surjective` follows by induction; its primed form takes a ring homomorphism with explicit compatibility on scalars. The special case `Ideal.logDerivative_map_mk` applies to the quotient by J when A is formally smooth over k, which supplies projectivity of the differentials. No smoothness of B is required.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/LogarithmicQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
