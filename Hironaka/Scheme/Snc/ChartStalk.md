# The stalks of the blow-up of a chart, read in the chart rings

Module `Hironaka.Scheme.Snc.ChartStalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

If an ideal sheaf D has section ideal Q on an affine open U, `comap_toSpecΓ_specIdealSheaf_of_ideal_eq` identifies the restriction of D with the sheaf from Q on Spec Γ(X,U). On a chart of an affine blow-up, `comap_chart_comap_π_specIdealSheaf` gives its total pullback by extending Q to the chart algebra. In the stalk, `map_stalkIdeal_comap_π_specIdealSheaf` then extends again to the localization at the chart prime, using the affine germ identification.

For adapted étale coordinates E on the affine open U, with J = (v_0, …, v_{r−1}), let b be a point of the blow-up of U along the restriction of Z. `exists_chart_point_map_stalkIdeal_eq` chooses j < r and a prime p of the chart ring Γ(U)[J/v_j] representing b, and identifies the stalk at b first with that of the affine blow-up of J and then with the localization at p. Under these two identifications the stalk of the inverse image of D restricted to U is Q·Γ(U)[J/v_j]_p, simultaneously for every D with D(U) = Q. The chart is chosen using generators of the center ideal, independently of D.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/ChartStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
