# Tools for the loop of `BED` along a smooth surjection

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedPullbackTools`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`IsPullbackComponents` tracks every reduced irreducible component of the inverse image of each original support, rather than treating the pullback of one ideal as one component. `mem_genericPoints_preimage_iff` describes these generic points for an open continuous map with the stated sobriety and Noetherian hypotheses. It gives `isPullbackComponents_componentIdeals` for smooth pullback triples. The component ideal upstairs contains the ordinary pulled-back ideal, and its generic point maps to the original generic point.

`centerContains_pullback_of_le` transfers absorption upstairs under flat pullback and that containment of ideals. Conversely, `centerContains_of_centerContains_pullback` descends absorption when `V(c)` is integral, `V(c′)` is reduced, the generic point of `V(c′)` lies over that of `V(c)`, and neither has been absorbed at an earlier stage: the generic points of the strict transforms then persist and correspond under the stage lift. `stopRule_aux` applies these implications by strong induction: if there was no earlier downstairs absorption, there was none upstairs either, and at the current index absorption of each lifted component is equivalent to that of its source. `exists_genericPoints_strictTransformSeq_pullback_last` transports compatible generic points to the last stages of a nonabsorbing prefix. These comparisons concern the full pullback sequence before erasing empty blowups.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedPullbackTools.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
