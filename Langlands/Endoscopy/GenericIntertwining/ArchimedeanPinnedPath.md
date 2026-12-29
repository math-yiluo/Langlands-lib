# Products for pinned classical paths

`PinnedPath` collects the matrix hypotheses for a composable pair of
signed permutations between standard Levis and a third representative
of their composite. It uses a root model and split diagonal shape at
the source, the regular levels at the middle and target, a splitting
frame respecting all three centres, and compact lifts whose readings
are the three pinned matrices. There is no hypothesis that the
representatives multiply.

`Paths` records realizations of the weight path and the absolute and
folded paths. `paths` chooses them using `classicalWeightPath` and
`classicalFold`. The results work with any such realizations.
`acts_first`, `acts_second` and `acts_direct` deduce the three actions
on central cocharacters from the frame. They give the level `grading`
and, through `RootModel.spectral_products`, the scalar formulas
`products`. `axis` identifies each supported shift in transported
coordinates. The `unit` lemma applies the identity normalization with
the trace axes of this grading.

`real_product` and `complex_product` use the blocks of a bounded
classical matrix parameter, the real lambda factors or the trivial
complex ones, and degrees one and two respectively in the normalized
absolute value. Both require an irreducible unitary coefficient,
Cartan paired root bases, a nonzero root volume scale, and the adjacent
wall tests for that scale and spectrum. They also require the block
action at minus one, given by `realBlockSign` or the complex block
determinants. For additive character parameter \(u\) the positive
factor scale \(m\) satisfies \(m^2=|u|\) over the reals and
\(m=\|u\|\) over the complex numbers.

The conclusions combine `SpectralProducts` with `IntegralData.ProductLaw`
for the same three root volume integrals. The latter gives existence
of normalized smooth families and composition for any choices of them.
`IntegralData.ProductLaw.imaginary` then specializes on smooth sections
at purely imaginary twists. The proof uses `RelativeGrading.real_product`
and `RelativeGrading.complex_product` with the faithfulness deduced
from the frame, simplifying the grouped complex lambda factors by
`constants_one`. The wall tests and block actions remain hypotheses.
