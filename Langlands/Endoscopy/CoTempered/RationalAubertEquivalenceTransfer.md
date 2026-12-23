# The connected equivalence in concrete coordinates

`finiteLengthPullbackEquivalence` restricts pullback by a topological
group isomorphism and pullback by its inverse to the full categories of
finite-length complex smooth representations. The unit and counit lift
from `pullbackEquivalence` because the subcategories are full.
Consequently `isEquivalence_transport` transfers any endofunctor that
preserves finite length and induces an equivalence on these objects.

This gives the following consequences of `rationalAubertAction_isEquivalence`
under `RationalAubertExactStatement`. They use the concrete group and
induction conventions for AGIKMS, Appendix B, Theorem B.2.3(1),(5) and
§B.3.

* `rationalLeviAubertAction_isEquivalence` applies the result for the
  connected reductive Levi scheme, transporting along
  `leviRationalPointHomeomorph` to the literal standard Levi. The order
  on the Levi roots is arbitrary.
* `RationalRealization.aubertAction_isEquivalence` uses the topological
  group isomorphism of the ambient rational chart.
* `OppositeParabolicData.leviAubertAction_isEquivalence` transfers the
  result for the standard Levi again, this time along the chart
  identification with the common Levi of the concrete parabolics.

In each case the equivalence property holds for the existing action on
the full subcategory, so full faithfulness applies directly to its maps.
