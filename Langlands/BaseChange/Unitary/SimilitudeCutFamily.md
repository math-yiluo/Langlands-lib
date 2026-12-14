# Projected trace families for all single-place variations

`SimilitudeTensorTest.cutFamily` postcomposes the family of single-place
variations with `archCut`, the orthogonal projection onto the fixed space of
the infinite convolution. Its definition includes an arbitrary bounded operator
on the input, allowing the quotient twist.

* `finiteDimensional_cutFamily` realizes a local substitution as a tensor after
  shrinking the finite level. The infinite component and its measure do not
  change, so the same orthogonal projection applies and `finiteDimensional_cut`
  bounds the range after substitution.
* `projected_cutFamily` gives `ProjectedAction` data provided the input operator
  intertwines the local action with the given twist, whose inverse is continuous.
  The proof uses `ProductTraceAction.projected_left`, which applies the product
  integration argument with an extra bounded operator commuting with the first
  factor. Moving it through the first integral makes it part of the fixed outside
  operator. In the application, single-place insertions are finite translations,
  so `cut_commutes_finite` supplies this commutation.
* `cutFamily_eq` assumes a projected infinite test with chart compatible at the
  original level and a connected reductive group. If the substituted local test
  is bi-invariant at that level in the chosen coordinates, it can be assembled
  at the original level. `cut_eq_of_projection` then removes the orthogonal
  projection, giving equality with `placeFamily` on these tests.

Thus the finite-rank hypothesis needed for a spectral expansion holds on the
whole local test space, with equality to the prescribed traces at the common
level.
