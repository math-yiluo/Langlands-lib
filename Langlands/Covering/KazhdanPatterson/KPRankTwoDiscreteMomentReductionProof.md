# From signed spherical moments to finite traces

`kpRankTwoDiscreteMomentReduction` proves
[the reduction](KPRankTwoDiscreteMomentReductionStatement.md) assuming both
finite-component existence and the signed discrete moment identity.

First, `KPDiscreteSquareComparison.simpleProductTrace` forms the disjoint
union of the local families on the covering and linear sides. At a chosen
covering index, `exists_integral_product_test` gives a product test with
natural-number trace coefficients throughout this union and nonzero
coefficient at that index. Projecting each factor by `antiGenuineProjection`
preserves every character value by `distribution_antiGenuineProjection`,
since both families have the prescribed coefficient action. Thus these tests
meet the hypotheses of [square separation](KPDiscreteSquareSeparation.md)
inside the allowed anti-genuine test space. The resulting linear index
supplies the irreducible family for the second alternative of
`HasSimpleProductTrace`. Applying the same projection identity to an arbitrary
product test gives the required unrestricted `HasSum`.

For the adelic assertion take the enlarged set from the moment hypothesis.
For each place there, `exists_kpTwistedFactorSplit` supplies local splitting
and topology data. Use the resulting locally compact, totally disconnected
local groups with their Borel structures and Haar measures. For every member
of the given packet family use the finite-component premise to choose the
irreducible admissible isotypic components. The moment hypothesis applies to
these choices. Its common linear spectrum has at most one index by
`KPCommonLinearSpectrum.subsingleton`, and the distinguished summand gives a
covering index. Finally `kpFinitePlace_genuine_of_isotypic` gives the scalar
action on every covering component, so the product trace argument applies.

The central character, packet and orthogonal decomposition are retained from
the conclusion. The implication uses no comparison of distinct packets and
leaves the global identity itself as a premise.
