# Restricted centers and their points over the base

Module `Hironaka.Scheme.BlowUpSequence.RestrictedCenters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The predicate `RestrictedCenterHasPointOver` asserts that some point of a specified center, lying on the corresponding strict transform of V(J), maps to x in the original base. The prefix identity `take_pullback` follows from the recursion for pullback of sequences.

For flat h : Y → X, `restrictedCenterHasPointOver_pullback_iff` shows that the predicate for the pulled-back sequence and the pulled-back ideal at y is equivalent to the predicate for the original sequence and J at h(y). Centers and strict transforms commute with flat base change and the stage square is cartesian, so a suitable point over h(y) can be lifted over y. For a closed immersion, `restrictedCenterHasPointOver_iff_of_isClosedImmersion` shows that the corresponding center of the restricted sequence has a point over y if and only if the predicate holds for the kernel of the immersion at the image of y. This time the stage lift is a closed immersion with image the strict-transform support; injectivity of the base immersion identifies the projected point. Both statements concern points, not equality of scheme-theoretic intersections.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/RestrictedCenters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
