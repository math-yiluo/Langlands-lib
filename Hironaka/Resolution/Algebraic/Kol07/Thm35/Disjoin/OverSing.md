# The disjoining centers lie over `Sing E`

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.OverSing`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`mem_sing_of_mem_meetLocus_two` says that if distinct indices of G map to distinct indices of a boundary E₀ and each support maps into the corresponding support, then a point lying on at least two members maps to `E₀.singularLocus`, the locus of pairwise boundary intersections.

`support_center_disjoinSeqAux_le` applies this at every disjoining step: strict transforms map into the preceding supports, so the same support comparison survives induction. `support_center_disjoinSeq_le` takes the original family itself as E₀. Thus every center lies over the original pairwise-intersection locus, not necessarily over the singular locus of the ambient scheme.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/OverSing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
