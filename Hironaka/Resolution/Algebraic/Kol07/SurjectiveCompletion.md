# The surjective completion of an étale pair

Module `Hironaka.Resolution.Algebraic.Kol07.SurjectiveCompletion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`completionScheme W TA` adjoins the finite affine open cover of the ambient scheme X of TA as disjoint summands to W. The map `completionDesc ψ` restricts to ψ on W and to the cover inclusions on the other summands. It is surjective regardless of ψ and étale if ψ is étale. `completionDesc_comp_over` and `comap_completionDesc_eq` preserve equality of the composites to Spec k and equality of ideal pullbacks, respectively, by checking summands.

In characteristic zero, `exists_completion_isPullbackOf` starts with affine W and two étale maps ψ, ψ′ with the same structure map to Spec k and equal pullbacks of TA’s ideal. For an empty boundary index type, the completed triple has the pullback data along both surjective étale maps, and every point of W has a common lift reproducing both point images. This is a disjoint-union construction, not completion of local rings.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/SurjectiveCompletion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
