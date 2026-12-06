# Étale equivalent hypersurfaces give étale equivalent blow-up sequences

Module `Hironaka.Resolution.Algebraic.MaximalContact.EtaleEquivSeqFunctor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`etaleEquivSeq_of_functor` takes an ordinary order-m sequence assignment B commuting with smooth morphisms and compares its values on triples with boundaries `E.append H` and `E.append H′`. Over a characteristic-zero field, suppose there is an `EtaleEquiv` for H and H′ relative to I and E. The common source must be over the field, with ψ a morphism over it, quasi-compact, separated and smooth of some fixed relative dimension; both original triples and both pullback triples must belong to the assignment domain.

The inverse images of the ideals and of the appended boundaries agree by the equivalence data, so the two pullback triples are equal. The smooth-compatibility formula normally deletes empty blow-ups. Here each étale image contains the cosupport, and every center of the original order-m sequence lies over it. Thus the pulled-back sequences have no empty centers and are equal before erasure. The original étale maps therefore witness `EtaleEquivSeq` for B's two outputs.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MaximalContact/EtaleEquivSeqFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
