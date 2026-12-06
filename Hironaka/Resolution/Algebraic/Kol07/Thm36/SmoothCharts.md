# The charts of Lemma 41, shrunk to basic opens

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.SmoothCharts`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Chart h embX embY d` consists of an affine open `W ⟶ Y`, an affine scheme `B` smooth of relative dimension d over `AX`, and a closed immersion making `W = X ×_{AX} B`. It also specifies a section G on `AY` and a closed immersion identifying the same W with `Y ×_{AY} D(G)`.

`exists_chart_mem` constructs such a chart through any point of Y when `h : Y ⟶ X` is smooth of fixed relative dimension d, both specified embeddings are closed immersions, and `AY` is affine. The proof first lifts h to a smooth ambient chart near the chosen point. It chooses a basic open in `AY` whose preimage lies in that neighborhood, lifts its defining section across the affine closed immersion into the new ambient, and restricts there to the corresponding basic open. Pullback pasting gives the two squares. The ambient relative dimension agrees with d by comparing the two dimensions on the nonempty restricted source of h.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/SmoothCharts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
