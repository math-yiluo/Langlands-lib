# Finitely many étale neighbourhoods cover the closed set

Module `Hironaka.Scheme.Smooth.EtaleCoverFinite`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be locally of finite type over a field and S closed in X. At each closed point p of S, suppose an étale neighborhood carries two étale maps to X sending its chosen point q to p. Any open neighborhood V of q still maps onto a subset containing p under both maps. The theorems `subset_iUnion_range_ι_comp_ψ` and `subset_iUnion_range_ι_comp_ψ'` use openness of these images and the Jacobson property to cover S, not just its closed points.

If X is compact, `exists_finset_subset_biUnion_range` chooses one finite set of indices covering S for both families. It applies compactness of S to the open intersections of the two images at each index. The conclusion records coverage by each family separately.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleCoverFinite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
