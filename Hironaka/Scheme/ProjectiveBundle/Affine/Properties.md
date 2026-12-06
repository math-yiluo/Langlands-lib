# Closed immersions into `Proj` and properness of the projective bundle of a module

Module `Hironaka.Scheme.ProjectiveBundle.Affine.Properties`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

A surjective graded ring map induces surjections on degree-zero homogeneous chart rings (`HomogeneousLocalization.Away.hironaka_map_surjective`): lift the numerator and take its homogeneous component of the required degree. With the irrelevant-ideal condition for the Proj map, `Proj.hironaka_isPullback_awayι_map` identifies the inverse image of a positive-degree chart with the chart of the image element. Hence `Proj.hironaka_isClosedImmersion_map_of_surjective`: a surjective graded ring map F : A → B whose image of the irrelevant ideal of A generates an ideal containing that of B induces a closed immersion Proj B → Proj A [Sta, Tag 01N0]; on each chart the morphism is Spec of a surjection, and being a closed immersion is local on the target.

For a finite R-module M, `finiteType_symmetricAlgebra` uses images of a finite spanning set to generate its symmetric algebra over degree zero. The theorem `affineProjectiveBundle.isProper_π` then applies properness of Proj over its degree-zero spectrum, followed by the degree-zero identification with R. The hypothesis here is finite generation, not local freeness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Affine/Properties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `HomogeneousLocalization.Away.map_surjective` is `HomogeneousLocalization.Away.hironaka_map_surjective` here; `AlgebraicGeometry.Proj.isPullback_awayι_map` is `AlgebraicGeometry.Proj.hironaka_isPullback_awayι_map` here; `AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective` is `AlgebraicGeometry.Proj.hironaka_isClosedImmersion_map_of_surjective` here.
- The header comment of the file says where it was copied from and what was changed.
