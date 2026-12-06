# The nerve of a realising piece family: faces, validity, the centres

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.Nerve`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The geometric nerve of a piece family consists of nonempty finite sets of live pieces with nonempty common intersection. If the family realizes a boundary, two pieces with the same label cannot meet, so labels are injective on each face. On a scheme smooth of relative dimension at most n over a perfect field with an SNC boundary, `card_le_of_mem_nerve` bounds each face size by n: its members give distinct regular parameters at a common point. `valid_of_realizes` combines this with downward closure for nonempty subfaces, the label bounds and a positive mark.

`support_faceIdeal` and `support_centerOf` give the face intersection and the union of center faces as the respective supports. `centerOf_ne_top` excludes a unit center for a nonempty family of nerve faces. For a combinatorially valid center, `existsUnique_mem_faceSet_of_isCenter` shows that every point in its support belongs to exactly one chosen face. Two faces through the point would have their union in the nerve, where injective labels and equality of the chosen label sets force the two faces to agree.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/Nerve.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
