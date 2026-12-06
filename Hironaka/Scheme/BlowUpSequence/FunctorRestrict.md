# Restriction of a blow-up sequence functor to a smaller class

Module `Hironaka.Scheme.BlowUpSequence.FunctorRestrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`OrderSeqAssignment.restrict` restricts an ordinary order assignment to a class `Dom′` contained in its original domain. `restrict_seq` identifies its value with the original sequence; the order proof and the absence of empty centers are inherited. `restrict_commutesWithSurjectionsIn` preserves commutation with surjective morphisms in a class `M`, using the inclusion of domains at both triples. It restricts the input class, not the underlying schemes or centers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/FunctorRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
