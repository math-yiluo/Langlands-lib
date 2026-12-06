# Simple normal crossings of the trivial total transform

Module `Hironaka.Scheme.Snc.TrivialSncData`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

An isomorphism π : B → X of schemes induces ring isomorphisms of stalks (`stalkMapEquiv`), which carry a regular system of parameters at π(x′) to one at x′ (`maximalIdeal_eq_span_range_stalkMap`, `natCast_eq_ringKrullDim_stalk_of_isIso`); regularity of schemes transports along π (`HironakaIsRegular.of_isIso`). With exceptional ideal π⁻¹Z, the strict transform of J along π is the inverse image of the saturation of J by Z, so its stalk at x′ is the image of the stalk of that saturation at π(x′), and x′ lies on it iff π(x′) lies on the saturation (`stalkIdeal_strictTransformAlong_of_isIso`, `mem_support_strictTransformAlong_of_isIso_iff`). For Z invertible (`HironakaIsInvertible`), a component D with D_x = Z_x is not on the saturation at x (`notMem_support_saturate_of_stalkIdeal_eq`).

For X with regular local rings, Z invertible and the snc data of each E_i and Z at their common points (`SncDataAt`), `exists_snc_data_trivialTotalTransform` gives, at x′ ∈ B, an injective assignment of the coordinates π♯z to the members through x′ of `trivialTotalTransformFamily`, the strict transforms followed by π⁻¹Z. It takes coordinates z at π(x′) with an injective assignment c for the components through π(x′) and, if π(x′) ∈ Z, an index j with Z_{π(x′)} = (z_j). A surviving component keeps its stalk and its index c(i); π⁻¹Z takes j, which no surviving component uses, since a component with index j coincides with Z near π(x′) and dies [Kol07, Definition 65].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TrivialSncData.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.IsRegular.of_isIso` is `AlgebraicGeometry.HironakaIsRegular.of_isIso` here.
- The header comment of the file says where it was copied from and what was changed.
