# The disjoining sequence: smooth snc centers and a disjoint end result

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Sequence`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a perfect field, let X be smooth and F an SNC family. For a finite indexed collection G of members of F with no (m + 1)-fold intersection, `disjoinSeqAux_isSmooth`, `disjoinSeqAux_hasSncWith`, and `isSnc_totalTransformSeq_disjoinSeqAux` show that the multiplicity-m disjoining sequence has smooth centers, that each center has normal crossings with the current total transform of F, and that this transformed family stays SNC. `meetLocus_strictTransformSeq_disjoinSeqAux` gives an empty pairwise-intersection locus for the final strict transforms of G.

The induction drops the largest allowed multiplicity at each step by blowing up its meet locus. The strict transforms of G remain among the members of the transformed family used at the next step. Taking G to be the entire initial boundary and m its number of members yields `disjoinSeq_isSmooth`, `disjoinSeq_hasSncWith`, `isSnc_totalTransformSeq_disjoinSeq` and `meetLocus_strictTransformSeq_disjoinSeq`. Pairwise disjointness refers only to the final transforms of the original members, not to the exceptional members.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Sequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
