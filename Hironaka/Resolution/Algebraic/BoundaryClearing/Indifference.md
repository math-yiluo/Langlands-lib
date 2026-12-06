# The data of Lemma 102 are indifferent to empty boundary members

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Indifference`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.BD.eraseEmb` restricts an order embedding of boundary indices after removing corresponding distinguished members. `isTopErasure_erase` shows that a deletion of empty members remains such a deletion on the erased families. For a fixed distinguished divisor, `rawSeqD_congr_F` compares raw outputs when the remaining boundary changes by an empty-member deletion and the input functor B is indifferent to such deletions. Restriction and total transform transport the deletion to the restricted marked triples; the common first blow-up and pushforward then give equal raw outputs.

Over characteristic-zero fields, `functor_seq_indifferent` compares the resulting sequences when distinguished positions correspond under the embedding and both triples are in `Domain n m j` (D-balanced, of maximum order exactly m); the distinguished members agree, so the first blow-up and pushforward coincide (`rawSeqD_congr_D`). `dataFunctor_seq_indifferent` transfers this to positive marks by using the same tuned ideal on both sides at maximal order and the empty sequence below the mark. `bdData_indifferentToEmptyMembers` assumes that the inductive assignments B are indifferent and gives the property at every mark; at zero the sequence depends only on the distinguished divisor. This comparison keeps the distinguished member, not necessarily its numerical position. The property is a bookkeeping property of this library's construction, not a statement of the sources. See [Kol07, 32] and [Kol07, 34.1].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Indifference.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
