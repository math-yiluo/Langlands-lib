# Clause (2) of marked order reduction: smooth morphisms, and indifference to empty members

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Smooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `bmoSeq_eraseEmpty_pullback` compares two inputs of `BMOClass n m` along an arbitrary smooth morphism, when the source triple is the pullback up to deletion of unit boundary members. Assuming each input BO assignment is indifferent to empty boundary members, the source BMO sequence equals the pullback of the target sequence after empty centers are deleted. The `tailAfterStep1_eraseEmpty_pullback` and `tailAfterStep2_eraseEmpty_pullback` identities compare the remaining steps along the last-stage lift composed with the isomorphism from erasure. Pullback and erasure of concatenations combine the two loops and the monomial step.

`commutesWithSmooth` packages this comparison with the exact compatibility for smooth surjections. `indifferentToEmptyMembers` specializes the up-to-units statement to the identity of the ambient: erasure does not change a BMO sequence because it has no empty centers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Smooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
