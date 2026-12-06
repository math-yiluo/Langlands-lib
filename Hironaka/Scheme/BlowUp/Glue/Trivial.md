# Trivial blow-ups, the isomorphism off the centre, degenerate centres, isomorphisms of the base

Module `Hironaka.Scheme.BlowUp.Glue.Trivial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`blowUp.isIso_π_of_isInvertible` says that blowing up an invertible ideal gives an isomorphism: the identity has a lift and uniqueness shows that lift is inverse to the projection. In that case `blowUp.map_exceptionalDivisor_of_isInvertible` says the exceptional divisor maps back to the centre, and the unit ideal blowup is an isomorphism (`blowUp.isIso_π_top`). On the complement `W` of the support of a general ideal, the inverse image of `I` is the unit ideal, so the inclusion `W → X` lifts into `π⁻¹(W)` and uniqueness makes the lift inverse to `π ∣_ W`: this is `blowUp.isIso_π_restrict_compl_support`, and `exists_π_eq_of_notMem_support` gives a preimage of every point off the centre. In contrast `blowUp.isEmpty_bot` says that the blowup of the zero ideal is empty, by covering with the empty affine blowups. Finally `blowUp.exists_mapIso` transports the blowup across an isomorphism of base schemes if the two centers match by pullback, by lifting in both directions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/Trivial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
