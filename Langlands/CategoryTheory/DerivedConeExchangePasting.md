# Pasting of derived cone exchanges via computation units

`derivedConeTriangleExchangeWithUnit_comp_hom₃` compares two consecutive
exchanges of derived cone triangles with a third exchange over the
composite comparison functors. The three source categories of the
natural transformations are Grothendieck abelian. Each exchange uses
the levelwise comparison isomorphisms and shift compatibility of
`DerivedConeExchangeWithUnit`.

The maps `ut` and `us` compare the source and target functors of the
third exchange with their respective composites. The two maps of the
third square, followed by the maps induced by `ut`, agree with the
pasted square preceded by `us`. The derived comparisons `cLt` and
`cLs` must realize `ut` and `us` on the images of every complex
through the levelwise isomorphisms.

The proof checks the derived equation on K-injective complexes. It
cancels the computation unit for the initial cone and the levelwise
isomorphisms at the final object. The equations for the exchanges with
the computation units apply on all complexes, including intermediate
images of K-injective complexes. The localized equation then follows
from `mappingConeTriangleExchange_comp_hom₃` and naturality of the
computation units and levelwise isomorphisms.
