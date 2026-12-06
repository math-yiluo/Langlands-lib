# Étale equivalence of blow-up sequences

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleEquivSeq`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`EtaleEquivSeq f I m B B′` specifies two étale maps from one scheme to X over the field, each with image containing the order-≥m locus of I. They pull back I to the same ideal, agree on the closed subscheme cut out by the maximal-contact ideal of that pullback, and pull back B and B′ to exactly equal blow-up sequences. This definition does not require the maps to cover all of X or assume an order condition on the sequences. `EtaleEquivSeq.refl` uses two identity maps. For a hypersurface comparison `EtaleEquiv`, `EtaleEquiv.isOver_ψ'` gives compatibility of the second map with the field structure once the first map is compatible, by equality of their composites to the field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleEquivSeq.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
