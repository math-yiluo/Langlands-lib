# Range of a normalized internal permutation

`DiscreteSeriesInternalNormalizedRangeStatement` concerns fine induction
from irreducible admissible discrete series blocks over \(\mathbb R\) or
\(\mathbb C\). A contiguous block refinement determines the coarse shape.
A permutation acts separately on the fine blocks of each coarse block,
with arbitrary complex inner and outer exponents. At parameters where the
fine normalized operator and each inner normalized operator have a regular
value, the fine range consists of the target functions whose coarse compact
slices lie in the span of products of vectors from the inner ranges.

The proof uses uniqueness of the singleton discrete series parameter to
identify the Langlands data in the fine and inner normalized presentations.
Relabeling the permuted target by coarse block and fine position identifies
the target with a flattened induction. `internalRefinementNormalizedSlice`
then supplies the tensor formula on coarse compact slices, and
`refinedSliceRange` converts that formula to the claimed range criterion.
This expresses the locality of the normalized operators used in
Mœglin–Waldspurger, §I.8, printed pp. 635–638, in the scalar induction model.
