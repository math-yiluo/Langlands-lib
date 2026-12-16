# Products and inversion in triangular charts

`pairCoordinates` sends $((x,y),(z,w))$ to $((x,z),(y,w))$.
It preserves the corresponding products of s-finite measures by reassociation
and the interchange of the two middle factors. Applying this twice to the
three coordinates of `triangularProductChart` and pushing forward by the
inverse charts proves `triangularGroupMeasure_prod`. Thus the measure formed
after grouping like coordinates is the product of the two original chart
measures. The identity is purely measure theoretic.

To account for inverse parameters in an orbit projection,
`invInvariant_of_biinvariant` proves inversion invariance of any σ-finite
two-sided invariant measure on a measurable group. On two copies of the
group, the measure-preserving maps of `Mathlib.MeasureTheory.Group.Prod`
send $(x,y)$ first to $(yx,x^{-1})$ and then to $(y,x^{-1})$.
Testing on a rectangle and cancelling the mass of a set of finite positive
measure proves the claim. The zero measure satisfies it directly.

`measure_inverted_cylinder` applies inversion invariance of a product to a
cylinder. The first side consists of inverse parameters seen through an
injective homomorphism. The other side is the preimage of a subgroup under
a homomorphism and is therefore unchanged by inversion. The resulting mass
is the product of the uninverted parameter mass and the subgroup preimage
mass. This uses the product formula on arbitrary rectangular sets.
