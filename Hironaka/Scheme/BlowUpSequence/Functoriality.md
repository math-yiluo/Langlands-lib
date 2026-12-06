# Functoriality for smooth morphisms: blow-up sequence functors and pullback

Module `Hironaka.Scheme.BlowUpSequence.Functoriality`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For both ordinary and marked triples, `isPullbackOf_pullback` says that the pulled-back triple of another file (perfect `k`, `Y` quasi-compact, separated and smooth of some relative dimension, `h` smooth over `k`) carries the pullback data, and `IsPullbackOf.comp` composes the pullback relation. `commutesWith_id` and `commutesWith_comp` (the middle triple in the class) give commutation with identities and composites. Smooth pullback in characteristic zero preserves the corresponding order-sequence condition, both on the raw pullback and after deleting empty centers (`isOrderSeq_eraseEmpty_pullback` and the marked counterpart). `eraseEmpty_pullback_of_surjective`: along a smooth surjection the pulled-back value of a functor has no empty centers, since an ideal whose inverse image under a surjection is the unit ideal is the unit ideal (`eq_top_of_comap_eq_top_of_surjective`) and the stage lifts are surjective. Hence `commutesWithSmooth_iff`: the erased formula on all smooth maps alone is equivalent to commuting with smooth morphisms.

`eq_of_pullback_of_covers` descends equality of raw sequences from a nonempty covering family of open immersions (`eq_of_pullback_openCover` for an open cover): it descends the first ideals by stalks (`eq_of_comap_eq_of_covers`) and then compares the tails on the induced cover of the first blowup. Nonemptiness of the index type is needed. Accordingly `commutesWith_of_openCover` checks commutation on a cover of the source. `commutesWith_of_surjective_comp` cancels a flat surjective refinement using injectivity of sequence pullback, assuming commutation with that refinement and with the composite. The analogous results for marked assignments use the same sequence-level equalities.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
