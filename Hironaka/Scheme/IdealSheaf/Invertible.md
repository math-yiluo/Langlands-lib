# Invertibility of an ideal sheaf read at the stalks

Module `Hironaka.Scheme.IdealSheaf.Invertible`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal J in a Noetherian ring, `Ideal.exists_isRegularGeneratorIn_away` spreads a generator a in J from the localization at a prime p to a localization at one element outside p, provided a generates the localized ideal and is a nonzerodivisor there. One clears denominators on a finite set of generators of J and annihilates the kernel of multiplication by a after localization, by clearing denominators on generators of the annihilator.

The theorem `isInvertible_iff_forall_stalkIdeal_eq_span` tests invertibility of an ideal sheaf on a locally Noetherian scheme by a nonzerodivisor generator at every stalk. A generator in the stalk is replaced up to a unit by the germ of a section of the ideal on an affine neighborhood, and the ring lemma spreads it to a basic open. Conversely, the local generators in the definition of invertibility localize to nonzerodivisors. The separate lemma `HironakaIsInvertible.exists_ne_zero_stalkIdeal_eq_span` records that the stalk generator is in particular nonzero.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.exists_ne_zero_stalkIdeal_eq_span` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.exists_ne_zero_stalkIdeal_eq_span` here.
- The header comment of the file says where it was copied from and what was changed.
