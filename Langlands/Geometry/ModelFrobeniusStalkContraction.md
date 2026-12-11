# Stalk contraction for model Frobenius

`ModelFrobeniusStalkContractionStatement` says that a positive iterate of model
Frobenius sends the maximal ideal of the stalk at the image point into the square
of the maximal ideal at the source point.

The proof `modelFrobeniusStalkContraction` factors the iterate as a change of
scalars by inverse field Frobenius followed by absolute Frobenius. The
factorization follows from the pullback universal property and the naturality
of absolute Frobenius. The absolute Frobenius raises each stalk element to the
corresponding power, which is at least two. The change of scalars induces a local
stalk map, so the square containment persists under the composition. This
extends the fixed rational point estimate in
`WeilConjectures.AlgebraicGeometry.Morphisms.FrobeniusContracting` to every
source point.

`map_maximalIdeal_stalkMap_etale_frobenius` gives the stalk ideal comparison for
an étale first leg and a second leg followed by a positive Frobenius iterate.
The map on stalks of the untwisted second leg is local. For the étale first leg,
formal unramifiedness identifies the image of the maximal ideal with the
maximal ideal on the support. The resulting containment has the exponent one
used in the contracting inequality for an étale leg. [Varshavsky, §2.3.2](https://arxiv.org/abs/math/0505564v2)
