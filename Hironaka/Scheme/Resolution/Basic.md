# Instances for the inputs of the algebraic main theorems

Module `Hironaka.Scheme.Resolution.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The structure morphism of `AlgScheme` is separated by its defining property. The morphism instance `AlgScheme.isOver_left` records that the underlying scheme map commutes with the structure maps. The constructors `AlgScheme.ofHom` and `AlgScheme.of` package a finite-type separated morphism to Spec k, respectively from an explicit morphism or from an existing structure map, without changing the underlying scheme.

For `Triple.smooth` and `EmbeddedPair.smooth`, forgetting the specified existence of a relative dimension still gives smoothness of the ambient structure morphism. These instances do not assert smoothness of the embedded subscheme.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Resolution/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
