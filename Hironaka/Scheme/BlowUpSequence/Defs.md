# Finite successions of monoidal transformations

Module `Hironaka.Scheme.BlowUpSequence.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Scheme.BlowUpSequence X` is either `nil X` or a first center ideal `D` on `X` followed by a sequence on `D.blowUp`. `length`, `stage`, `center`, and `stageMap` are recursive; a center at index `i` is on the stage before step `i`, and `composite` is the last stage map to `X`.

`weakTransformSeq`, `strictTransformSeq`, `boundarySeq`, and `totalTransformSeq` iterate the weak transform, strict transform, reduced boundary ideal, and ordered total divisor family respectively. `pullback` along `h : Y ⟶ X` blows up inverse images of the centers: the first center becomes `D.comap h`, and the tail is pulled back along the induced map of blow-ups `Scheme.Hom.blowUpMap h D`. `pushforward` along a closed immersion instead maps each center ideal under the successive lifted closed immersions. Neither operation includes an admissibility condition in its definition. `eraseEmpty` drops a unit center using its projection isomorphism to transport the tail, but keeps nonunit centers even when their projections are isomorphisms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
