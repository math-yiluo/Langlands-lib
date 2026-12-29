# Matrix models on the two sides of reduction

The comparison uses the formula `PinnedWordSign.lieMat_word_rootVector`.
`Leading.lieMat_raw` applies it to the ordered list of simple labels obtained
from a chart word. Thus each root matrix is the image of `Leading.wordMatrix`
over the integers. Both fields here are infinite, which supplies the scalar
in the simple-lift formula.

* `Leading.local_model` uses the matrix realization of a Chevalley model
  from `FacetOrbitDepthModel`. The chart built from words gives the
  nonnegative valuation bound required by that construction. The realization
  retains the weights of the integral data in the chart lattice.
* `Leading.split_model` restricts the tautological representation of the
  Chevalley model along the inverse pinned isomorphism. Its differential is
  the injective map from the Lie algebra to model matrices. After undoing
  the base change in the expansion, `pinnedLieMatrix_toral_coords` evaluates
  the toral summand on the same weights. The word calculation gives each
  remaining summand by linearity.

These are internal formulas for charts with prescribed word vectors. The
initial choice of simple-root data remains a parameter of both constructions.
