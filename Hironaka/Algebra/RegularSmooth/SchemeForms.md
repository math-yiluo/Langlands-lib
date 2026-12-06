# Scheme forms of "smooth implies regular" and of the dimension of a smooth stalk

Module `Hironaka.Algebra.RegularSmooth.SchemeForms`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For f : X → Spec k locally of finite type over a field, `Scheme.isRegularAt_of_mem_smoothLocus` gives regularity at a point of the smooth locus by applying the algebraic criterion on an affine neighborhood. This direction does not require k perfect.

If f is smooth of relative dimension n, `Scheme.Hom.exists_affineOpen_isStandardSmoothOfRelativeDimension` gives at each point an affine open with coordinate algebra standard smooth of relative dimension n. The nonempty base open in this presentation is all of Spec k, so the base ring of sections is k. When k is perfect, `Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension` gives dim 𝒪_{X,x} + trdeg_k κ(x) = n by transporting the affine prime-localization formula through the stalk isomorphism. At a closed point, the corresponding prime of the affine neighborhood is maximal, giving dim 𝒪_{X,x} = n (`Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/SchemeForms.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
