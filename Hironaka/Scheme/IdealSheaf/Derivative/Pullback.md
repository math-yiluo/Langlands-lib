# `D(f^*I) = f^*D(I)` for a smooth morphism `f`

Module `Hironaka.Scheme.IdealSheaf.Derivative.Pullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For f : Y → X over a field k via the structure map of X, `Scheme.Hom.isScalarTower_stalkAlgebra_stalkMap` identifies the scalar tower k → 𝒪 at f(y) → 𝒪 at y. If f is smooth, `Scheme.Hom.formallySmooth_stalkMap` shows that each stalk map is formally smooth, since every point lies in the smooth locus. `Scheme.Hom.formallySmooth_stalk` shows that the stalk of a scheme smooth over k is formally smooth over k, as a localization of a standard smooth affine chart; `Scheme.Hom.essFiniteType_stalk` shows that, for a structure map locally of finite type, the stalk is essentially of finite type over k.

When both the structure map of X and f are smooth, `derivative_comap_of_smooth` identifies the derivative of the inverse image ideal with the inverse image of the derivative ([Kol07, Lemma 74 (4)]). The proof compares stalks: at y with x = f(y), both sides have stalk the derivative of I_x extended to 𝒪_{Y,y}, by the stalk descriptions of the derivative and of the inverse image and by `Ideal.derivative_map_of_formallySmooth`, which applies because 𝒪_{Y,y} is formally smooth over 𝒪_{X,x} and Ω of 𝒪_{X,x} over k is finite projective. The equality iterates by `derivativeIter_comap_of_smooth`. The structure map on Y is the composite, and there is no characteristic-zero hypothesis here.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
