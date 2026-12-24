# The inner radical and the inversion space

For a lift $w$ with representative one and opposite refinements of an inner pair $T$ in the zero Levi of $L$, `Refines.inner_eq_reverse` identifies $T$'s nilradical with `w.reverseSpace` as submodules of the ambient algebra. `inversionBasis` transports a basis along this equality. Every basis vector retains its ambient value.

The proof uses the sum formula `ParabolicPair.refinement_nilradical`. It gives inclusion in the target nilradical. The Cartan differential carries the inner space into the opposite inner space, which lies in the source nilradical. Applying the Cartan differential once more gives inclusion in the opposite source nilradical. These two inclusions give a linear map to the inversion space.

In the group, exponentiating an inner vector and projecting to the quotient gives the same point as applying the inversion-space exponential and the complement homeomorphism to its image. Indeed both exponentials have the same image under the faithful map to units. The inner exponential followed by the quotient homeomorphism is surjective and the other composite is injective, so the linear inclusion is surjective.

`exp_inversionBasis` gives the pointwise identity in basis coordinates. `quotient_expVolume` applies it to the quotient measure of any nonnegative extended multiple of exponential volume. The resulting measure is the pushforward of the same multiple of additive coordinate volume by `reverseExpHomeomorph` followed by `complementHomeomorph`. The proof uses functoriality of pushforward. Applying the result to the opposite refinement and `cartanBasis` also describes the reverse measure in `Refines.reverse_expVolume`. The argument is independent of how the basis is chosen.
