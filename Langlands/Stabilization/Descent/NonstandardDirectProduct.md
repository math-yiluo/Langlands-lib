# Direct products and the nonstandard comparison

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
VI.5.6, p. 699, reduce the comparison for a product of two triples to
those for its factors. `NonstandardDirectProductStatement` gives
sufficient conditions for this reduction in the measured setting of
VI.5.6 (4)–(5), pp. 698–699.

Fix three presentations over one number field and one finite set of
places. Think of the third as the product of the first two.
`Presentation.Product` specifies the following data and identities.

* On each side at each place there are linear product coordinates on
  the third Lie algebra and an external product of compactly supported
  smooth tests with the usual pointwise formula in these coordinates.
* Each measured regular row for the third triple has two factor rows.
  On each side there is a bijection between its rational orbit indices
  and the pairs of factor indices. On external products the normalized
  orbital values multiply up to a scalar common to the whole row,
  including both sides. The bijections may differ on the two sides.
* On each side separately, the multilinear forms representing the stable
  unipotent coefficients in exponential coordinates multiply on external
  products, using the specified Haar measures.

Then external products of matching test families match. If both factors
satisfy tensor correspondence, the third satisfies `Presentation.Conclusion`
under the additional hypotheses `Product.Regular`. These require finite
stable slices on the source side of the third presentation. At each place
there must be a topology on its target tests in which the linear span of
external products is dense. The target coefficient slices must be continuous,
as must the source slices after pullback by the inverse isomorphism of stable
quotients and the projection from target tests. Only separate continuity in
each place is required. The conclusion includes tensor correspondence,
uniqueness, finite slices on both sides and substitution on matching germs.

This criterion does not construct the product of pinned groups, prove the
orbital and coefficient factorizations, or establish these analytic
hypotheses for a particular topology.
