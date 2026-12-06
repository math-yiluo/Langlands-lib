# From étale equivalence to formal equivalence

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleToFormal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`formallyEquivalentAt_of_etaleNbhdPair` constructs formal equivalence at p on a scheme smooth over a field from a pointed étale pair over p with trivial residue extensions and a common field structure. The pair must identify the pulled-back contact ideals, the ideal I and all boundary ideals as appropriate, and agree on the subscheme defined by the maximal-contact ideal. The formal k-automorphism on the ring is the second completed pullback followed by the inverse of the first. It maps the completed H′ ideal to H and preserves the completed I and boundary ideals.

The agreement gives stalk-map differences in the stalk ideal of the closed subscheme. To extend the difference condition to completions, approximate at every finite order by a stalk element and use closedness of the extended ideal. The latter follows from exactness of completion on finitely generated modules and separatedness of the completed quotient. `formallyEquivalentAt_of_etaleEquiv` uses the same argument when a global equivalence is given together with a common point over p and both residue maps are isomorphisms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleToFormal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
