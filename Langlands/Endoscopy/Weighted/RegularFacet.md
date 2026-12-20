# Matching ordinary classes inside regular stable towers

`RegularFacetStatement` is an intermediate reduction for `RegularLieTower.ComparedAtFacet`.
Take two regular parameters for the same based datum, action and Levi, with a
`LabelField` over the same finite field $k$ on each side. Assume the Levi condition,
invertibility of the Weyl group order over the algebraic closure of $k$, and
`RegularParameter.Matches`. Fix a regular Lie tower at each parameter.

The towers then have labelled charts with the same label. Each chart is
`Aligned` with its tower, meaning that a single Levi Weyl element carries its
geometric point to the chosen point of the tower and relates their character
coordinates. Each tower admits a family of reduction measures, and the two
`compactRatio` values agree.

For **any** pair of charts for a common label on the two tori, their projections
identify exactly the same pairs of cocharacters. To deduce `ComparedAtFacet`,
supply families of reduction measures and a relation matching the two recursions
with coefficient one and relating the roots. At each related pair of terms the
additional hypothesis `CommonFacets` asks for ordinary indices on the images of
the integral Levi coroot span, a common positive count and dimension for the
hyperspecial mass at $q=|k|$, and equality of the two `facetTerm` values whenever
the ordinary classes have a common lift in that span. The count and dimension
may depend on the related terms. The statement leaves these individual integral
equalities as hypotheses.

This formulation combines the lattice description in `OrdinaryMatching` with
the comparison of regular charts and reduction measures. The common kernel of
the projections makes the ordinary class correspondence independent of the
chosen lift. Equality of compact ratios lets both summands use the same volume
in `ComparedAtFacet`.
