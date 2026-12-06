# Transport of the order conditions to the componentwise sequence

Module `Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Scheme.BlowUpSequence.pullback_ofCenters` identifies the pullback of a sequence made from a list of ideals with the sequence of the pulled-back list. It follows inductively from the first-centre formula and functoriality of ideal pullback. For an ambient scheme smooth of fixed relative dimension over a characteristic-zero field, `Hironaka.Sequence.isOrderSeq_ofCenters` gives an exact-order d sequence when the centre supports are pairwise disjoint and their product defines a smooth centre of order d with simple normal crossings against the given boundary. On the complement of all but one support, every step but the one for that support is a blow-up with empty centre; off all supports every step is empty. A sequence whose centres are all empty is of order d for any triple (`isOrderSeq_ofCenters_top`), and one with a single non-empty centre satisfying the conditions of [Kol07, Definition 66] is of order d (`isOrderSeq_ofCenters_of_single`). The proof transports the order and boundary conditions to this open cover, compares the families up to appended empty members, and descends the order-sequence condition along the cover.

`isIso_subschemeMap_center_ofCenters` uses disjointness alone to identify each intermediate centre with its original closed subscheme. On the complement of the other supports all earlier blow-ups are isomorphisms, and this remains so upon base change to the corresponding centre. Consequently irreducibility and regularity of the original centres pass to the intermediate ones (`irreducibleSpace_center_ofCenters`, `isRegular_center_ofCenters`). See [Kol07, Definition 66] and [Kol07, Warning 20].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ComponentwiseTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
