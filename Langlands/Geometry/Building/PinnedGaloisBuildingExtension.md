# The pinning-induced scalar extension to a Galois splitting field

Let `k` carry a surjective multiplicative integer valuation with Henselian
valuation ring, and let `K/k` be finite Galois. Take compatible lower building
data `B` and a Galois-compatible pinning `P` over `K` whose descended closed
torus represents the whole centralizer of the chosen maximal split torus of
`B`. The normalized target is the apartment of the split torus `T_K` for the
surjective integer normalization of the prolonged valuation.

The common-valuation origin over `K` and its descended lower origin come from
`QuasiSplitChevalleyApartment`. At the integer normalization,
`normalizedSplitChevalleyOrigin` uses the same pinning and the same pinned
Chevalley model. The values of the two split origins differ by the positive
ramification factor, through their identical split root coordinates. Both
normalizations have at least three values by surjectivity of the respective
integer valuations.

`IntegerValuationBuildingData.pinnedGaloisBuildingExtension` applies
`splitReducedExtension` with those three points. The opposed root pairs come
from rank-one factorization. An order-one unit supplies common translated
source apartments, and maximality of the split upper torus gives injectivity
of its chart. The resulting map sends the lower unadjusted Chevalley point to
the unadjusted point of the same pinning over `K`. It is equivariant and
satisfies `IsGaloisScalarExtension`, with the independently normalized affine
direction equal to the ramification factor times the natural direction.

Its apartment chart is `IntegerValuationBuildingData.pinnedApartmentExtension`,
the affine map of `splitApartmentExtension` with these origins and factor.
`pinnedGaloisBuildingExtension_apartment` identifies the map with this chart
on the apartment, and `pinnedGaloisBuildingExtension_smul` records its
equivariance for extension of rational points.
`range_pinnedApartmentExtension` states that the image of the chart is the
whole set of points of the normalized split apartment fixed by every
`k`-automorphism of `K`.

On an upper apartment for the same split torus at the same integer valuation,
uniqueness of the split apartment class and the Galois characterization give
a unique injective map satisfying that characterization.
`exists_pinnedExtension_of_eq` states the same for any apartment class `A` of
the split torus whose valuation is equal to the integer normalization of the
prolonged valuation. It provides an equivariant embedding into `A` and an
apartment chart whose image is the whole Galois-fixed part of `A`. Stating it
for an equal valuation lets it apply when the normalized valuation of `K` is
obtained through an intermediate field.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Construction 6.1.21,
§6.5 and §7.9.2 give the pinned origins, the scaling convention and the affine
extension. This module covers finite Galois extensions splitting the prescribed
centralizer torus.
