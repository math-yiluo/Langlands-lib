# The disjoint union of the étale neighbourhoods

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleEquivSigma`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For X smooth over a field, `etaleEquivOfFamily` assembles an `EtaleEquiv` from pairs of étale maps on a family of schemes Wᵢ, if the two respective unions of images each cover the cosupport and the pairs satisfy the field, ideal and agreement conditions. The common scheme is the coproduct of the Wᵢ. Field compatibility and the ideal identities are checked on the summands. Agreement is checked on the cover of the closed subscheme defined by the maximal-contact ideal, which restricts on each summand to that summand's own maximal-contact ideal.

`nonempty_etaleEquiv_of_forall_isClosed` specializes this to a scheme smooth of fixed relative dimension in characteristic zero and one pointed étale neighborhood pair over every closed point of the cosupport. The chosen opens must contain the respective lifted points and satisfy the comparison conditions. The images are open, so covering the closed points covers the whole closed cosupport by the Jacobson property. This coproduct can be infinite.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleEquivSigma.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
