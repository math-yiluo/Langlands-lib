# A smooth scheme with preconnected underlying space has one relative dimension

Module `Hironaka.Scheme.Snc.RelativeDimensionConstant`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme over a field, `dimCount` adds the dimension of the stalk and the transcendence degree of its residue field. On an affine standard smooth chart of relative dimension m over a perfect field, `ringKrullDim_stalk_add_trdeg_of_isStandardSmoothOfRelativeDimension` gives value m, by the corresponding formula for the localized section ring.

A scheme smooth over k is covered by standard smooth affine charts, each of some relative dimension, possibly different ones (`exists_affineOpen_isStandardSmoothOfRelativeDimension'`). The above computation makes `dimCount` locally constant over a perfect field (`isLocallyConstant_dimCount`). On a nonempty preconnected smooth scheme it is constant, and `exists_smoothOfRelativeDimension_of_preconnectedSpace` uses the common value to give one relative dimension for the structure morphism. Preconnectedness rules out assigning distinct dimensions on different open-and-closed parts.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/RelativeDimensionConstant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
