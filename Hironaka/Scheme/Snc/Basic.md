# Divisor families: total transform along a morphism, appending a member

Module `Hironaka.Scheme.Snc.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The operation `DivisorFamily.totalTransformAlong` along a morphism π and a chosen exceptional ideal takes the strict transform of each old component and appends the exceptional ideal last. It is a family operation, not the ideal-theoretic total pullback of each component. The operation `DivisorFamily.append` simply adjoins an ideal on the same scheme as the last component. Both use the lexicographic sum of the old indices and a singleton.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
