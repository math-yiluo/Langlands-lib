# The class of Lemma 102 is closed under étale pull-backs covering the cosupport

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.ClassEtalePullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `Hironaka.BO.bdClass_closedUnderEtalePullbackOverCosupp` proves that the class of [Kol07, Lemma 102] is closed under the étale pullbacks over the marked cosupport encoded by `ClosedUnderEtalePullbackOverCosupp`. Étale pullback adds zero to the smooth relative dimension, smooth pullback does not increase maximum ideal order, and the pulled-back boundary family retains its index set. The cosupport-coverage assumption belongs to the closure interface; the dimension and order inequalities in the proof do not use it.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/ClassEtalePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
