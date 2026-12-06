# Admissibility across the Harris scalar cover

The ambient group is `HarrisUnitaryGroup n I d`, the multiplier-one
subgroup of the real similitude group in signature coordinates. The scalar
circles lie in its compact subgroup `harrisUnitaryCompact n I d` because
their matrices commute with the signature matrix at the distinguished
place. `harrisDetOneProductCompact` is the pullback of that compact subgroup
to the determinant-one product.

Let `K` be any subgroup of `HarrisUnitaryGroup n I d` containing all the
scalar circles, in any dimension `n`. The preimage of `K` under the product
cover is the product of the circle tuples and the determinant-one pullback
of `K`. Removing the scalar factor of a preimage point proves this
assertion. The cover restricts to the homomorphism
`harrisSignatureSubgroupCover` from that product to `K`. In positive
dimension `0 < n` this homomorphism is surjective and open: restricting the
open quotient map of the product cover to the preimage shows that it is an
open quotient map onto `K`
(`isOpenQuotientMap_harrisSignatureSubgroupCover`).

The theorem `isAdmissible_harrisDetOneProductRestrict_iff` compares the two
admissibility conditions in positive dimension `0 < n`. The bounded action
has the scalar circles acting through a continuous homomorphism
`c : (I → Circle) →* ℂ`. Admissibility of the restricted action for the
determinant-one pullback of `K` is equivalent to admissibility of the
whole action for `K`. In one direction an intertwiner for the whole
subgroup is also an intertwiner on the pullback. In the other direction,
twist a finite-dimensional representation of the pullback by the scalar
character. Its intertwiners inject into the intertwiner space for the
pullback of the whole action along the subgroup cover. That space is
finite-dimensional by `finiteDimensional_intertwiningMap_of_isQuotientMap`
and admissibility of the whole action. This step uses the open quotient
property, hence `0 < n`.

This is the product form of the comparison in `SignatureUnitaryCentralCoverAdmissibility`.
