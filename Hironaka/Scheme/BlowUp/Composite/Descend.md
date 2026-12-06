# The descended centre in chart coordinates

Module `Hironaka.Scheme.BlowUp.Composite.Descend`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blowup chart at `c` over an affine open `U`, `appLE_chart_eq` computes the restriction of the projection's section map as `Γ(X,U) → Γ(X,U)[I(U)/c]` under the chart and global-sections isomorphisms. It follows by factoring through the spectrum of the chart ring. `appLE_chart_mem_ideal_iff` then identifies membership in the sections of an ideal `L` on the chart open with membership of the algebra-map image in `chartIdeal I L U c`.

For a locally Noetherian base and any spanning set `s` of the center ideal on `U`, `mem_ideal_map_iff_chart` tests membership in the section ideal of `L.map (blowUpπ I)` precisely by this ring membership on every chart of `s`. The spanning condition makes the chart images cover the inverse image of `U`, and the Noetherian hypothesis makes `blowUpπ I` proper, hence quasi-compact, as the pushforward criterion `mem_ideal_map_iff_of_le_iSup` requires.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Composite/Descend.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
