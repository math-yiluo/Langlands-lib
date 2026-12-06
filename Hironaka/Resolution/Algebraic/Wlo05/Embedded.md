# Włodarczyk's embedded desingularization sequence `BED`

Module `Hironaka.Resolution.Algebraic.Wlo05.Embedded`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `bmoOneRun` takes the dimension-free marked sequence at mark one. `HasAbsorptionAt` says that a center contains the strict transform of one of a finite set of tracked members. `bedAux` keeps the prefix strictly before the first such center, not the blowup of that center. At the end of the prefix, `isolatedTriple` (an instance of `isolatedAt`) replaces the marked transform by its colon by the reduced ideal of the union of strict transforms of the absorbed members. The algorithm continues with the strict transforms of the other members. `card_remainingComponents_lt` gives termination since selection deletes a member and taking an image cannot increase cardinality. If there is no absorption, the whole marked mark-one run is retained.

`componentIdeals` takes the reduced ideals of the closures of the generic points of the original support. `BED` starts `bedAux` on these members at mark one. The definition alone does not require the initial boundary to be empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/Embedded.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
