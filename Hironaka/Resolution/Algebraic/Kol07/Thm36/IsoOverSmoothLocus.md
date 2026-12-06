# No restricted centre over a smooth point

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.IsoOverSmoothLocus`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed embedding, `isClosed_setOf_restrictedCenterHasPointOver` shows that the locus where some center meets the strict transform over a base point is closed. It is the finite union of images of the centers of the restricted sequence under proper stage maps. `restrictedCenterHasPointOver_take` identifies the predicate for a prefix with the corresponding predicate for the full sequence.

Over a characteristic-zero field, `restrictedCenterHasPointOver_iff_of_etale_pair` compares the center incidence for two étale maps from a common affine scheme to an empty-boundary triple, with equal composites to the field and equal pulled-back ideal. Completing the pair to smooth surjections gives equal pullbacks of any compatible assignment, and comparison at a common lift proves the equivalence for each truncated center.

For an integral scheme closed-embedded over k in such a triple with defining ideal TA.I, `not_restrictedCenterHasPointOver_of_mem_smoothLocus` upgrades avoidance of the generic point to avoidance of all smooth points, assuming the assignment commutes with smooth surjections. If incidence occurred on the smooth locus, the closed incidence locus and its open complement there would both contain closed points. The étale comparison at such a pair contradicts different incidence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/IsoOverSmoothLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
