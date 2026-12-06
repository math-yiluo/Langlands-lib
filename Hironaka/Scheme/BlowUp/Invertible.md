# Invertible ideals

Module `Hironaka.Scheme.BlowUp.Invertible`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Ideal.IsInvertible` requires a principal generator that is a nonzerodivisor on a basic neighborhood of each prime, chosen from the ideal before localization. `IsRegularGeneratorIn` records this property in a specified algebra. It is preserved by algebra isomorphism and localization. The unit ideal is invertible; `IsInvertible.mul` takes products after refining the basic neighborhoods of the two generators, and `IsInvertible.map_away` restricts an invertible ideal to a localization.

`IsInvertible.of_mul` proves the converse for both factors. On a basic open, express a regular generator of `J₁J₂` as a finite sum of products. The proportionality coefficients of these summands to that generator sum to one. Refine at a coefficient that avoids the prime; that product differs from the regular generator by a unit. Its factors are nonzerodivisors and generate their respective extended ideals by cancellation. The refinement can be written as one localization over the original ring.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Invertible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
