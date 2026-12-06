# Theorem 97: étale equivalent blow-up sequences are equal

Module `Hironaka.Resolution.Algebraic.MaximalContact.Theorem97`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eq_of_pullback_eq_of_agreeOn` compares two blow-up sequences under flat maps from a common scheme. If the pulled-back sequences agree and satisfy `IsMarkedOneSeq M`, the maps agree on `V(M)`, and the centers of the original sequences are in the images of their corresponding stage lifts, then the original sequences are equal. It applies the sequence induction with `agreeOn_blowUpMap` as the one-step descent of agreement.

`eq_of_etaleEquivSeq` specializes this to a scheme smooth of fixed relative dimension over a characteristic-zero field, a positive mark m, and two exact-order-m sequences for the same ideal, possibly with different boundaries. Their `EtaleEquivSeq` supplies a common pullback and agreement on the pulled-back maximal-contact subscheme; covering the cosupport gives the required stagewise coverage. The conclusion is equality of the sequences themselves.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/Theorem97.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
