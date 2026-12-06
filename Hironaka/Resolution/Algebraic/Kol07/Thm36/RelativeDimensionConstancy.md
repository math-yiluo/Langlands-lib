# The relative dimension of a smooth morphism between reduced equidimensional schemes is constant

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`exists_smoothOfRelativeDimension_ι_comp` gives an open neighborhood of each source point on which a smooth morphism has a fixed relative dimension. `exists_smoothOfRelativeDimension_of_irreducibleSpace` obtains one dimension for an irreducible source: the neighborhoods overlap, so the dimensions agree by uniqueness on the nonempty intersections.

Over a characteristic-zero field, `smoothOfRelativeDimension_sub_of_smoothLocus` assumes X and Y reduced and locally of finite type, with smooth loci of fixed relative dimensions dX and dY, and a smooth k-morphism h : Y → X. Then h is smooth of relative dimension dY − dX. On each nonempty neighborhood where h has dimension n, density of the two smooth loci and openness of h give a nonempty open passing through both smooth loci. The same structure map on this open has relative dimensions dY and n + dX, so these are equal. Locality proves the asserted dimension everywhere.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/RelativeDimensionConstancy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
