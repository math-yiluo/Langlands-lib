# The total-transform theorem on the predicates

Module `Hironaka.Scheme.Snc.TotalTransformChartComputation`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The file states, on the predicates `IsSnc`, `HasSncWith`, `IsSncAt` and on `totalTransform`, the ingredients of the theorem that the total transform of a simple normal crossing divisor E under the blow-up π : B_Z X → X along a centre Z having simple normal crossings with E is again snc ([Hau14, Proposition 5.3]; [Kol07, Definition 25]). It derives them from results of `Hironaka.Scheme.Snc.TotalTransformSnc` and `Hironaka.Scheme.Snc.TotalTransformOffCentre`, which take the snc data as explicit hypotheses; `hasSncWith_data` and `isSnc_data` unfold the two predicates into that data. The theorem itself, `totalTransform_isSnc`, is assembled in `Hironaka.Scheme.Snc.TotalTransformSmoothBlowUp`.

Throughout, E is snc and E has snc with Z.

- `exists_isSncAt_totalTransform_of_mem_support`: for X smooth over a perfect field k, at every point x′ of the exceptional divisor F, closed or not, there are coordinates at x′ for which the total transform satisfies Kollár's conditions (1)–(3) [Hau14, Proposition 5.3; Proposition 5.4].
- `exists_isSncAt_totalTransform_of_notMem_support`: off F the coordinates at π(x′) given by `IsSnc` pull back along the stalk isomorphism; no smoothness is assumed here (the morphism to Spec k is an unused argument).
- `isSmoothDivisor_totalTransform_component`: for X smooth over a perfect field, every member of the total transform, each strict transform and F, is a smooth divisor of B_Z X.

The section on strict transforms restates, for x′ ∈ F over x with snc coordinates z at x, Z_x = (z_l : l ∈ s) and a component E^i = (z_c): if c ∉ s, the strict transform has stalk (π*z_c) at x′ (`stalkIdeal_strictTransform_of_notMem`) and contains x′ iff E^i contains π(x′) (`mem_support_strictTransform_iff_of_notMem`); if c ∈ s and e generates the exceptional ideal at x′, then π*z_c = u e and the strict transform has stalk (u) (`exists_stalkIdeal_strictTransform_eq_span_of_mem`, [Hau14, Proposition 5.4 (7)]); and where π*z_c itself generates the exceptional ideal, x′ is not on the strict transform (`notMem_support_strictTransform_of_stalkIdeal_eq`, [Hau14, Definition 6.2]).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TotalTransformChartComputation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
