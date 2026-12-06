# The affine computation of the inverse image ideal sheaf

Module `Hironaka.Scheme.BlowUp.InverseImage`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`comap_ofIdealTop_Spec_map` describes inverse image of an affine ideal sheaf by extension along the ring map, by transporting the closed immersion of the quotient ring through the affine pullback square. `comap_fromSpec` expresses restriction to an affine open in the same way. For `f : Y → X` and affine opens `V ⊆ f⁻¹(U)`, `hironaka_ideal_comap_of_le` computes the inverse image sections by mapping `I(U)` along `f.appLE`. `map_germ_ideal_comap` gives the corresponding germ calculation.

`exists_affineOpen_generator_of_isInvertible` assumes the pulled-back ideal is invertible and a point of `Y` lies over an affine `U`. It finds an affine neighborhood `V` over `U` where a nonzerodivisor generator comes from a single section of `I(U)`. On a preliminary affine open, express a generator of the pullback as a finite combination of section images. After dividing those images by the generator the coefficients of proportionality generate the unit ideal; one is a unit on a basic open about the point. This improves abstract local principal generation to generation by an image from the original ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/InverseImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_le` is `AlgebraicGeometry.Scheme.IdealSheafData.hironaka_ideal_comap_of_le` here.
- The header comment of the file says where it was copied from and what was changed.
