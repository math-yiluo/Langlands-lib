# Lifts of closed immersions to blow-ups

Module `Hironaka.Scheme.BlowUp.ClosedImmersionLift`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For closed `j : Y ↪ X` and ideal `D` on `X`, `isClosedImmersion_blowUpMap_of_isClosedImmersion` makes the induced map of blowups a closed immersion. `ker_blowUpMap_of_isClosedImmersion` identifies its defining ideal with the strict transform of `ker j` along the blowup of `D`, using the exceptional ideal of `D`. For a subscheme inclusion this follows by the isomorphism of its strict transform with its own blowup; for an arbitrary closed immersion one first uses the isomorphism to its scheme-theoretic image. `blowUpMap_comp_eq` factors lifts of composites by uniqueness, transporting the twice-pulled-back center.

`comap_map_of_isPullback` identifies the pullback of the ideal pushed forward along a closed immersion with the pushforward of the pulled-back ideal in a Cartesian square, by comparing kernels of the same base-changed closed subscheme. `isPullback_blowUpMap_of_isPullback` lifts the square to blowups if the horizontal base change `h` is flat, using flat base change and uniqueness of the lifts. The closed-immersion results assume no flatness. The lift along an isomorphism is an isomorphism (`isIso_blowUpMap_of_isIso`), and the instance `Scheme.instIsClosedImmersionPushforwardBlowUp` makes `pushforwardBlowUp j Z` a closed immersion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/ClosedImmersionLift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
