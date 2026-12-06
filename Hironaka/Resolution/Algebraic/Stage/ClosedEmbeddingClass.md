# The class of the source of a closed embedding

Module `Hironaka.Resolution.Algebraic.Stage.ClosedEmbeddingClass`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a characteristic-zero field, `hasDimLE_of_closedEmbedding` transfers a dimension bound from the ambient smooth triple to the source of a closed immersion. If the source is nonempty, choose a closed point in it. Its image is closed, the stalk map is surjective, and at both points the stalk dimension equals the respective smooth relative dimension. The empty source admits dimension zero. The dimension comparison itself does not require a morphism over the base field.

For a closed embedding of marked triples, `bmoClass_of_closedEmbedding` combines this inequality with equality of the marks to transfer `BMOClass n 1` to the source. It does not require an empty boundary.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Stage/ClosedEmbeddingClass.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
