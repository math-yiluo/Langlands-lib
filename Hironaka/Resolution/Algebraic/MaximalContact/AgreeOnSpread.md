# From agreement on a completed stalk to agreement on a neighbourhood

Module `Hironaka.Resolution.Algebraic.MaximalContact.AgreeOnSpread`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`fromSpecStalk_comp_eq_of_stalkMap_eq` compares morphisms taking t to the same point: equality of their transported local-ring maps at t implies agreement on the spectrum of the stalk at t. `exists_openImmersion_comp_eq_of_lift` treats an immersion into a locally Noetherian scheme Z that equalizes two morphisms. If the map from the spectrum of the stalk at z lifts to the immersion, an open neighborhood of z equalizes the maps. The lift forces the kernel of the closed part of the immersion to vanish at the stalk, and hence on an open near z.

`exists_agreeOn_of_forall_completionMap_sub_mem` applies this to an étale neighborhood pair at a point of a locally finite-type scheme over a field. If the differences between the two maps on completed local rings lie in the completed ideal of M, then on an open neighborhood of the lifted point the two morphisms agree on the closed subscheme cut out by M. Faithful flatness of local completion first descends the differences to the stalk ideal; the equalizer argument is then applied on the closed subscheme itself. Off the support of M, restriction to its complement suffices.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/AgreeOnSpread.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
