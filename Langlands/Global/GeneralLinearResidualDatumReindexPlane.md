# Changing the order of intervals in a grouped integral

`reindexCentre e` pulls real centres back by a permutation from new indices to old ones. Permuting the summands in the rank-weighted centre equation proves that this is well defined in both directions. The inverse uses the inverse permutation.

`reindexImaginary` conjugates this linear equivalence by the two `intervalCentreEuclideanEquiv` maps. The square of the norm is the sum of the squared centres weighted by the interval lengths, by `norm_sq_intervalCentreEuclideanEquiv`. This sum is also unchanged, giving a linear isometry. The slot identity `slots_reindex` now gives `planeParameter_reindex` at every spectral index. The isometry preserves Euclidean volume, so a change of variables proves `groupedEntry_reindex` for any integrand on the spectral parameters, with Lean's convention for the Bochner integral. This equality alone does not imply integrability.

`SeparatedModHalf.reindex` uses injectivity of the permutation. For `IsAdmissibleCentre.reindex` the permutation fixes the prefix pointwise, hence sends the tail to itself. This preserves all inequalities between prefix and later positions as well as the spread bound within the tail.

These are coordinate consequences of the definition of a height interval chart. They justify changing the insertion position of the stationary singleton in the grouped plane integral in the bookkeeping of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §III.6, pp. 662–664.
