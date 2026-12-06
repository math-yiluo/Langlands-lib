# Smooth blow-ups of order `m` are Zariski-local: descent of Definitions 65 and 66

Module `Hironaka.Resolution.Algebraic.Kol07.Prop37.Prop37Local`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a jointly surjective family of open immersions, `hasSncWith_of_covers` descends the normal-crossings condition of a boundary with a center by transporting regular parameters through stalk isomorphisms. `ordAlongEq_of_covers` and `leOrdAlong_of_covers` descend the exact and lower order bounds along the center: a generic point remains generic on an open neighborhood meeting its component. `smooth_subschemeι_comp_of_covers` descends smoothness of the center over the base. For triples, `Triple.isOrderBlowUp_of_isPullbackOf_covers` and `MarkedTriple.isOrderGeBlowUp_of_isPullbackOf_covers` combine these: a center whose inverse images are smooth blow-ups of order `m` (order `≥ m` in the marked case, Definition 65) for pullback-data triples on a covering family of open immersions is one for `T`. `Triple.isOrderBlowUp_of_coverDesc` and its marked version start from the inverse image on the affine-cover coproduct `X' = ∐ Uᵢ`, restricting first to the summands.

Over a characteristic-zero field with smooth ambient scheme of fixed relative dimension, `isOrderSeq_of_covers` and `isOrderGeSeq_of_covers` show that the corresponding order condition for a sequence is local on such a cover. After descending the first center’s clauses, the weak or marked ideal transform and the total boundary transform are compared on the induced cover of the blow-up, so induction applies to the tail.

`Triple.exists_isOrderSeq_pullback_eq_of_agreeOnOverlaps` and the marked analogue descend compatible local sequences with their order conditions for pullback triples. `Triple.exists_isOrderSeq_pullback_coverDesc_eq` and `MarkedTriple.exists_isOrderGeSeq_pullback_coverDesc_eq` give the same result for the affine-cover coproduct, assuming equality of the sequence pullbacks to its kernel pair.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Prop37/Prop37Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
