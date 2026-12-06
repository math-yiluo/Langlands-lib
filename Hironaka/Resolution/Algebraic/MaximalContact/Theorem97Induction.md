# Theorem 97: the setting and the induction, in marked form

Module `Hironaka.Resolution.Algebraic.MaximalContact.Theorem97Induction`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eq_of_pullback_eq_of_agreeOn_of_step` assumes a one-blow-up agreement lemma. For flat maps ψ and ψ′ under which two sequences have a common pullback C, suppose they agree on the subscheme defined by M, C satisfies `IsMarkedOneSeq M`, and each original center is in the image of its corresponding pullback-stage map. Then the original sequences are equal. Induction on C first descends equality of the two first centers via flatness and agreement on their common preimage. The assumed lemma propagates agreement through the blow-up on the subscheme defined by the mark-one transform of M. The tail inherits center coverage and the transformed ideal containment, so induction applies.

`eq_of_etaleEquivSeq_of_step`, under the same one-blow-up hypothesis, derives that two étale-equivalent sequences of order m for (X, I, E) and (X, I, E′) are equal, over a characteristic-zero field with X smooth of relative dimension n and m ≥ 1; no other property of I is used. It takes M = MC(ψ*I), on whose subscheme ψ and ψ′ agree by the étale equivalence. The pullback of an order-m sequence along ψ is again of order m (`EtaleEquivSeq.isOrderSeq_pullback`); Corollary 77 at j = m − 1 and reducedness of the smooth centers give `IsMarkedOneSeq` (`EtaleEquivSeq.isMarkedOneSeq_pullback`); and each étale image contains the cosupport, so the stage lifts cover the centers (`EtaleEquivSeq.centersInRange`). The stage lifts of an étale map are étale (`etale_pullbackStageHom`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Theorem97Induction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
