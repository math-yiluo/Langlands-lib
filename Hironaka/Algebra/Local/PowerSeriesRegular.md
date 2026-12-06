# `K⟦X₁, …, Xₙ⟧` is a regular local ring of dimension `n`

Module `Hironaka.Algebra.Local.PowerSeriesRegular`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field K, A = K⟦X₁, …, Xₙ⟧ is regular local (`isRegularLocalRing_mvPowerSeries`) of Krull dimension n (`ringKrullDim_mvPowerSeries`). Induction adjoining one formal variable at a time gives n ≤ dim A. The variables generate the maximal ideal, giving at most n generators, so the regularity criterion applies; regularity identifies the dimension with the minimum number of generators and gives equality. In characteristic zero `RegularCoords.stdMvPowerSeries` supplies the standard regular coordinates with these hypotheses discharged.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/PowerSeriesRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
