# Gluing of ideal sheaves along an open cover

Module `Hironaka.Scheme.BlowUp.GlueIdealSheaf`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`GlueCompat` requires ideals on the members of an open cover to agree after pullback to each pairwise overlap. `GlueIdx` refines the cover by affine opens inside its members, ordered by inclusion of their images. `GlueIdx.trans` lifts one open into another when their images are nested, and `comap_trans` transports compatibility to those transitions using the overlap square.

The local closed subschemes form a functor whose inclusions have Cartesian transition squares (`glueNatTrans_equifibered`). Relative gluing produces `glueScheme` over `X`; on a refined cover member, its projection pulls back to the local closed immersion. Being a closed immersion is local on the target, so the glued morphism is closed and `glue` takes its kernel. `glue_comap` recovers the original ideals on the original cover, by equality of stalks from their affine refinements. `glue_unique` uses that equality of ideal sheaves can be checked on the covering opens.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/GlueIdealSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
