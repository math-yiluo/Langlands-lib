# Simultaneous lift of the complex components

For the rank-two tensor of Kazhdan–Patterson, *Metaplectic forms*, §II.3 over a totally complex field, `kpRankTwoComplexEval` sends an archimedean matrix to its matrix in the chosen complex coordinates at one place. Taking all these matrices and applying the given continuous local splittings gives a family of lifts with trivial finite components.

The family map is continuous by factoring through the restricted product requiring level membership at all finite places. After applying the cover map, the adelic projection equals the inclusion of the original archimedean matrix, as can be checked at each place.

`eventually_eq_coverMap_kpRankTwoComplexLiftFamily` compares a small cover element with the simultaneous lift of the infinite part of its projection. Both lie in a neighbourhood where the adelic projection is injective. When the original projection is purely archimedean the two projections agree, so the elements are equal. This identifies the translates needed to construct a smooth slice.
