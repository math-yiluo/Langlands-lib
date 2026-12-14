# Stable refinements of tensor levels

`SimilitudeTensorLevel.shrink` replaces the subgroups at the retained places by smaller open subgroups and keeps all measures. The new product subgroup is closed inside the original compact subgroup. It is also open since only finitely many more open conditions occur. In every finite product formula the enlarged set of places already contains all the retained places, so the conditions imposed outside it have not changed.

`SimilitudeTensorLevel.exists_fixed_refinement` chooses the smaller levels so that each retained component is bi-invariant and each subgroup is preserved by a given continuous periodic endomorphism. It assumes stability of the original levels outside the retained set. At a retained place `commonCompactOpenBiInvariance` fixes the test on both sides. Intersect the inverse images of this subgroup along one period. The zeroth term ensures containment, a cyclic shift preserves the intersection and the last iterate provides a preimage for each point of the intersection. The identity endomorphism with period one gives the ordinary case.

This adapts the finite-level construction used in the trace comparison of Clozel, Duke Math. J. 61 (1990), pp. 294–295, to the product Haar conditions of `SimilitudeTensorLevel`. It applies after choosing the components of a tensor test, including the stabilizing bumps.
