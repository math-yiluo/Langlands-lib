# Relative normalization in the smooth locus

For a locally finitely presented map `p : X ⟶ Spec k` from a locally
Noetherian scheme, let `j` be the inclusion of its smooth locus.
`smoothLocusNormalization` is Mathlib's relative normalization of `X` in
`j`, with structural map `fromSmoothLocusNormalization`. Normalization
commutes with base change along `j`, which is an open immersion. The
self-pullback of `j` has an isomorphism as its second projection. Its
relative normalization is therefore its source. This gives the pullback
square that identifies the smooth locus with its preimage in the
normalization. In particular, pullback on sections over each open in the
smooth locus is an isomorphism.

On an affine node neighbourhood of a reduced scheme the smooth part is
the basic open of the sum of the chart coordinates. Its ring of functions
is the localization at that element. Mathlib's comparison for the
section ring of the relative normalization identifies it with the integral
closure in this localization. The calculation in `NodeChart` shows that
this ring is finite over the chart ring and has exactly two maximal ideals
contracting to the node. Translating between affine points and prime ideals
gives the two distinct points of the fibre. The affine stalks at them are
discrete valuation rings. If a section of the normalization vanishes at
both points, it lies in the intersection of the branch ideals, and that
intersection is the image of the node ideal. The section thus pulls back
from the original chart. This is the vanishing case of the local
additive equalizer in the Stacks Project, *Algebraic Curves*, Example 15.2
(Tag 0C1J). The fibre calculation corresponds to Lemma 19.11 (Tag 0CBW).

For a proper semistable curve the node neighbourhoods and smooth affine
opens cover `X`. The previous calculations give finiteness of the
normalization map and surjectivity on points. The smooth locus is dense
in the normalization by the dominance of the map into a relative
normalization. Surjectivity then implies that the smooth locus is dense
in `X`. Since `X` is reduced, the normalization map is scheme-theoretically
dominant and pullback of sections on every open is injective. Its fibres
are discrete, so points over a closed point are closed.

Over an algebraically closed field the normalization is smooth of
relative dimension one. At a closed point over the smooth locus, the
open isomorphism identifies the stalk with the one-dimensional stalk of
the original curve. At a closed point over a node, the discrete valuation
criterion in `DiscreteValuationSmooth` gives smoothness, and the valuation
ring has dimension one. The normalization is Jacobson by local finite
type over the field, so smoothness at the closed points gives smoothness
everywhere. The dimension calculation at those points gives the relative
dimension.
