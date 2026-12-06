# Local parameters adapted to a smooth center

Module `Hironaka.Scheme.Smooth.AdaptedCoordinates`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The stalks of a scheme smooth over a field are regular local rings (`isRegularLocalRing_stalk`). If the closed subscheme V(Z) is itself smooth over the field, `isRegularLocalRing_quotient_stalkIdeal` shows that 𝒪_{X,x}/Z_x ≅ 𝒪_{V(Z),x} is regular at every x ∈ V(Z).

Over a perfect field, for ambient smooth relative dimension n and center smooth relative dimension n−r with r ≤ n, `ringKrullDim_quotient_stalkIdeal_add` computes the dimension drop in the local rings at any point of the center as r. The two smooth dimension formulas have the same residue transcendence degree because a closed immersion induces a residue-field isomorphism. Then `exists_adaptedParameters` uses the regular local ring and its regular quotient to choose a regular system of parameters of 𝒪_{X,x} whose first r members generate Z_x. The parameter count at a general point is the dimension of the local ring; `exists_adaptedCoordinates` identifies it with n at a closed point.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/AdaptedCoordinates.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
