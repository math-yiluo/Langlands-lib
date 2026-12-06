# The boundary of an erased sequence embeds into the boundary of the sequence

Module `Hironaka.Resolution.Algebraic.Kol07.EraseEmptyEmbedding`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.IsTopErasure` expresses deletion of empty boundary members by an order embedding: matched ideals agree and all omitted ideals are unit ideals. It is reflexive, transitive and preserved by pullback along any morphism. `IsTopErasure.totalTransform` preserves deletion across a blow-up because strict transform fixes the unit ideal and the appended exceptional indices match. The sequence version also tracks the index of every surviving original member.

`EraseEmbeds` compares two final families along a morphism of last stages: members match after pullback, omissions pull back to unit ideals, and the embedding sends the index of the transform of each original member to the index of the transform of its image under a given map `e₀` of original indices. `eraseEmbeds_eraseEmpty` applies it to a sequence and the result `S.eraseEmpty` of deleting the blow-ups with centre the unit ideal, along `S.eraseEmptyLastHom`, with `e₀` the identity. Inductively, a nonempty first centre is retained on both sides; an empty one is an isomorphism whose induced exceptional member is a unit ideal, so the tail is transported along the inverse and that extra boundary index is dropped. `exceptionalFamily_eraseEmpty_embeds` restricts the embedding to the exceptional subfamilies, identifying the erased exceptional family with an ordered deletion of unit members of the pulled-back original exceptional family. This is not an equality of ordered families with identical index sets. `monoEquivOfFin_totalTransformSeq_of_lt` records that the first `card E.ι` positions of the final family are the transforms of the original members, in order. See [Kol07, 32].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/EraseEmptyEmbedding.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
