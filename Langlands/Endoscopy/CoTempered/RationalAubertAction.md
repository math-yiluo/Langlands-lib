# Transport of connected Aubert duality

A `LocalGroup.RationalChart` fixes the rational point group and the
root data defining the standard parabolics. Its `aubertFunctor` and
`aubertAction` are the rational Aubert functor and its finite-length
restriction with these choices.

For a `RationalRealization` of a concrete topological group $G$, first
pull a smooth representation back to rational points along the chart
equivalence. Apply the connected functor of AGIKMS v3, Appendix B,
Definition B.2.2 and Theorem B.2.3(1), pp. 158–159, and pull back along
the inverse equivalence. This defines `RationalRealization.aubertFunctor`.
The counit of `SmoothRep.pullbackEquivalence` gives `aubertFunctorIso`,
a natural identification after returning to rational points.

Pullback keeps the underlying linear maps, so it is complex linear. It
also preserves finite length. Composing the preservation results for
the three functors gives `aubertFunctor_preservesFiniteLength`.
`RationalRealization.aubertAction` restricts the composite to the full
subcategory of finite-length smooth representations of $G$. Both the
composite and its restriction are additive and complex linear.
