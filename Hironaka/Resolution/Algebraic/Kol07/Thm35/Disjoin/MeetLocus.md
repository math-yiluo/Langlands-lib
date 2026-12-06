# The meet loci and the disjoining centers: lattice facts

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.MeetLocus`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`mem_meetLocus_iff` characterizes membership as lying on all members indexed by some subset of size m. The loci decrease with m (`meetLocus_antitone`), start at the whole space for m = 0 and are empty for m above the number of members. `sing_eq_meetLocus_two` identifies the boundary’s pairwise-intersection locus with the multiplicity-two locus.

`support_disjoinCenter` identifies the center support with the meet locus, since the support of a product is the union of the supports and that of a sum is their intersection. `meetLocus_comap` and `disjoinCenter_comap` commute with pullback along arbitrary morphisms; for the ideal this uses preservation of finite products and sums. `length_disjoinSeqAux` and `length_disjoinSeq` count the scheduled blow-ups, including those with empty centers. The length is m − 1 in the auxiliary sequence, with subtraction in ℕ.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/MeetLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
