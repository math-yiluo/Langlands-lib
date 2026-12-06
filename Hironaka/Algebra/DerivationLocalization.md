# Extending a derivation to a localization

Module `Hironaka.Algebra.DerivationLocalization`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let A be a commutative k-algebra and M a submonoid of A. A k-derivation D of A extends to a k-derivation `Derivation.hironakaLocalization` of M⁻¹A. On a fraction a/s the value is (sD(a) − aD(s))/s² (`Derivation.localization_mk`); on the image of A it agrees with D (`Derivation.hironaka_localization_algebraMap`). No domain or nonzero-denominator hypothesis beyond membership in M is imposed.

The underlying function is `Derivation.localizationFun` (value on fractions: `Derivation.localizationFun_mk`). The quotient rule is shown to respect the localization relation by applying D to the equality after clearing denominators. Fraction representatives then give additivity, k-linearity and the Leibniz identity. The extension is unique (`Derivation.eq_localization_of_algebraMap`): a k-derivation D′ of M⁻¹A agreeing with D on the image of A must equal it, since the Leibniz identity applied to (1/s)·s = 1 forces D′(1/s) = −(1/s)²D(s) and hence the value on every fraction. The zero derivation extends to zero (`Derivation.zero_localization`), and if D₁D₂ = D₂D₁ on A then their extensions commute on M⁻¹A (`Derivation.localization_comm`): the commutator of the extensions agrees on A with the extension of zero, so it is zero by uniqueness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/DerivationLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `Derivation.localization` is `Derivation.hironakaLocalization` here; `Derivation.localization_algebraMap` is `Derivation.hironaka_localization_algebraMap` here.
- The header comment of the file says where it was copied from and what was changed.
