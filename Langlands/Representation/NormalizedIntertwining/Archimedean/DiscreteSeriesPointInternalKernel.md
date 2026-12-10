# Kernels of regular normalized internal permutations

`DiscreteSeriesInternalNormalizedKernelStatement` concerns two internal permutations
of a common refinement with irreducible admissible discrete-series inducing blocks
over ℝ or ℂ. Each permutation has regular normalized values on the full induction
and on the inner inductions.
If the two inner values have equal kernels in every coarse block, their full
values have equal kernels.

The comparison is an induction-in-stages argument for the segment analysis in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de
l'École Normale Supérieure 22 (1989), Lemma I.8(ii), printed pp. 634–638.
`internalRefinementNormalizedSlice` gives the tensor formula for a normalized
value on each coarse compact slice. Uniqueness of the parameter lists aligns
the normalizing factors in the full and inner presentations.

For one kernel inclusion, the map with the larger inner kernel descends to the
quotient by the smaller kernel. The first isomorphism theorem realizes this
quotient as the first image, and a linear extension gives a factor map on the
first target. The induced factors compose on the tensor span of the source
slices. Thus a zero slice for the first full value forces a zero slice for the
second. The coarse unipotent radical is contained in the radical of the
permuted fine shape. Iwasawa factorization then recovers the full value from the
coarse compact slices. Exchanging the permutations gives the other inclusion.

`range_comp_eq_range_of_ker_le` applies the same linear factorization to range
equalities under precomposition. If precomposition preserves the range of a
map, it preserves the range of any map with a larger kernel on that source.
