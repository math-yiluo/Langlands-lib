# The order of an ideal and regular systems of parameters in a local ring

Module `Hironaka.Algebra.Local.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative local ring R with maximal ideal 𝔪, `IsLocalRing.ord` assigns to an ideal I the supremum in ℕ∞ of the integers r for which I ⊆ 𝔪ʳ. As a supremum it can be ⊤; the zero ideal has order ⊤, while Kollár's order at a point is defined for nonzero ideals [Kol07, Definition 47]. `IsLocalRing.HironakaIsRegularSystemOfParameters` is the predicate that a tuple generates 𝔪 and that its length equals the Krull dimension of R. This predicate is stated for a local ring without a separate regularity hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `IsLocalRing.IsRegularSystemOfParameters` is `IsLocalRing.HironakaIsRegularSystemOfParameters` here.
- The header comment of the file says where it was copied from and what was changed.
