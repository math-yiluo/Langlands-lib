# The total transform of an snc divisor under a smooth blow-up

Module `Hironaka.Scheme.Snc.TotalTransformSmoothBlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme smooth over a perfect field, `totalTransform_isSnc` gives SNC for the family of strict transforms and the last exceptional divisor after blowing up a center with SNC with the original SNC family. The proof combines regularity of each component subscheme and the parameter descriptions on and off the exceptional support. The individual claims are `isSmoothDivisor_strictTransform` and `isSmoothDivisor_exceptionalDivisor`.

The variant `totalTransform_isSnc_of_isInvertible` needs X smooth over a field that need not be perfect, but asks the center to be invertible (`HironakaIsInvertible`), so that the blow-up is trivial [Kol07, Definition 65]. The projection is then an isomorphism, but strict transform is the inverse image of saturation by the center, not always of the original component. The local argument removes coincident equations, keeps the surviving parameters, and adds the center. The stated local noncontainment in `strictTransform_eq_comap_of_isInvertible` is what lets saturation leave a component alone.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TotalTransformSmoothBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
