# Reduction of finite localization to rational moves

`LeadingPositionsReductionStatement` isolates the geometric inputs to the
construction of the common lists in `LeadingPositionsStatement`. It assumes
`FacetPositionDescentStatement` for each field universe and
`FacetAcrossStatement` for each ordering of the two field universes.
The conclusion retains the full hypotheses and conclusions of
`LeadingPositionsStatement`, including disjointness of the double cosets,
the common grade maps and the description of the preimages of the fixers.

This implication comes from applying `PositionList.exists_paired` to
representatives that carry the original position to the same admissible
position and induce the same map on the grade. To cover the support in one
field, descent gives a rational representative in the changed apartment
and comparison supplies a partner in the other field. The second support
requires the reverse ordering. Comparison in the centralizer in both
directions also lets one test equality of double cosets in either field.
The reduction separates these rational moves from the compactness argument
that makes the lists finite.
