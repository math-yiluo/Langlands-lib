# Consequences of a cartesian square of schemes

Module `Hironaka.Scheme.BlowUp.BlowUpMapSquare`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In a Cartesian square of schemes with projections `fst` and `snd` over `f` and `g`, `range_fst_of_isPullback` identifies the set-theoretic image of `fst` with `f ⁻¹'(range g)`, by transporting the image formula for the chosen pullback through its isomorphism. `property_of_isPullback` transfers any morphism property stable under base change from `g` to `fst` by flipping the square. The range equality does not assert that `fst` is a closed immersion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/BlowUpMapSquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
