# The total transform at a point of the exceptional divisor

Module `Hironaka.Scheme.Snc.TotalTransformOnCentre`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth over a perfect field k, π : B_Z X → X the blow-up along Z, F its exceptional divisor and D a finite family of ideal sheaves on X. Suppose that at the points x of Z to which π(x′) specializes there are snc data [Kol07, Definition 24 (4)]: a regular system of parameters z of 𝒪_{X,x}, an injective assignment D_{i,x} = (z_{c(i)}) for the D_i through x, and Z_x = (z_l : l ∈ s). Then `exists_totalTransformData_of_mem_support_of_specializes` shows, for x′ ∈ F, that the stalk of F and the stalks at x′ of the inverse images π⁻¹(D_i) have the shape `TotalTransformData` of Hauser's chart computation (the proof of [Hau14, Proposition 5.3]; [Hau14, Proposition 5.4]; [Hau03, Appendix C]), and that π⁻¹(D_i)_{x′} ⊆ F_{x′} implies D_{i,π(x′)} ⊆ Z_{π(x′)}. The point x′ need not be closed. `exists_totalTransformData_of_mem_support` is the same statement with the snc data assumed at every point of Z.

The proof uses the data at one point. X is Jacobson, so π(x′) specializes to a closed point x₀, which lies on Z (`exists_closedPoint_specializes`). On an affine neighbourhood of x₀ where X has constant relative dimension (`exists_affineOpen_smoothOfRelativeDimension`), the data at x₀ spread to a chart of étale coordinates adapted to Z on which the components through x₀ are coordinate hyperplanes and the others are absent (`exists_etaleCoordinatesAdapted_of_snc`). The chart contains π(x′), a generization of x₀. The point x′ lifts to the blow-up of the chart (`exists_restrictHom_eq`) and to a prime of a chart ring, where the chart computation of `Hironaka.Scheme.Snc.ChartSncData` gives the shape; it transports back to 𝒪_{B,x′} along ring isomorphisms and open immersions (`TotalTransformData.of_ringEquiv`, `TotalTransformData.of_comap_isOpenImmersion`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Snc/TotalTransformOnCentre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
