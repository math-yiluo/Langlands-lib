# Functoriality of the disjoining sequence

Module `Hironaka.Resolution.Algebraic.Kol07.Thm35.Disjoin.Functorial`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a flat h : Y → X, `disjoinSeqAux_comap_of_flat` and `disjoinSeq_comap_of_flat` identify the sequence for the pulled-back family with the pullback of the original sequence, as an equality before removing empty centers. The center ideals commute with pullback, strict transforms commute with flat pullback, and the map between blow-ups is flat by base change, permitting induction. `disjoin_functorial` specializes to smooth maps; `disjoin_functorial_eraseEmpty` applies deletion on both sides.

Under an equivalence of finite index types preserving the component ideals, `disjoinCenter_equiv` identifies the centers by reindexing the subsets in the product. Induction gives `disjoinSeq_of_equiv`, so changing the order of the labels does not change the sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm35/Disjoin/Functorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
