# Tensor assembly after choosing the components

`SimilitudeRefinedTensor` expresses the existence of a factorizable test with prescribed archimedean and finite components. Each local level is contained in the original one and stable under the specified endomorphism. Outside the retained set it equals the original level. The refinement `SimilitudeTensorLevel.shrink` keeps all measures fixed. This formulation allows one to choose a small support at a stabilizing place before fixing the level there.

`similitudeRefinedTensor` assumes a common positive period for the continuous endomorphisms, stability of the original levels outside the retained set, a finite convolution presentation at infinity and level indicators outside the set. Apply `exists_fixed_refinement` to obtain bi-invariance at the retained places. Elsewhere the level indicator is invariant on both sides by `subgroupIndicator_mem`. These are precisely the local conditions for `SimilitudeTensorTest.ofFactors`, which keeps the given components by construction.

`similitudeRefinedTensor_of_aut` deduces the period on points from the same power identity on a group scheme automorphism by iterating postcomposition. Both results are internal consequences of the tensor and refinement constructions.
