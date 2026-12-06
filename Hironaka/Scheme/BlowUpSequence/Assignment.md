# Assignments of successions of blow-ups

Module `Hironaka.Scheme.BlowUpSequence.Assignment`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`ResolutionAssignment k` assigns a blowup sequence to each separated finite-type scheme over `Spec k`. `EmbeddedDesingularizationAssignment k` assigns one to each ideal sheaf on such a scheme with smooth structure morphism; the sequence is on the ambient scheme. The only field of either structure is the sequence assignment. These structures impose neither smoothness of the centers nor resolution or functoriality properties on the assigned sequences.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Assignment.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
