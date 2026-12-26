# From residual tests to normalized induction

`residualInduction` proves [ResidualInductionStatement](ResidualInduction.md).

## Where to put the Arthur shift

Expand the central vector as the sum of the coordinate generators. After subtracting the padded residual vector, the remaining terms come in pairs of isomorphic blocks. Their sums lie in the relation space. This constructs `inclusion`, by the same calculation as for the [normalizer](NormalizerGroup.md). The kept labels give determinant preservation. The residual Arthur element is the projection of the target Arthur element, which is constant on isomorphic places. The [projection formula](../Packet/ComponentInclusion.md) therefore proves equality after padding and passing to the quotient.

At a padded representative, the negative places are precisely the images of the residual negative places. Subtract their multiset from the total block identity to obtain the positive multiset. In particular one can take the **actual** ordered embeddings at $z=s+s_P$ and $\operatorname{pad}_e(z)$. The distribution at the latter equals that at $\operatorname{pad}_e(s)+s_Q$ by the quotient calculation. This avoids changing the embedding when the representatives differ.

## Comparing the character sums

The Arthur shift has determinant zero, so the original support condition at $\operatorname{pad}_e(s)$ works at $\operatorname{pad}_e(z)$. Contract the given constant term. Determinant preservation and the component condition on the constant term imply the correct residual support. Apply the weighted contraction formula of [parabolic descent](../ECR/ParabolicDescentProof.md). For tensor sums of length one use ECR2 at both keys. For every other length use the two explicit tensor relations. The factor comparison `Factors.value_eq` for each linked pair identifies the sums. Undoing the shift gives the supported identity.

## Recovering the marked occurrences

Apply [supported branching](../ECR/SupportedBranching.md) with local linear independence and the determinant comparison where required. On the list of pairs of residual occurrences and summands keep the residual character. Expanding the induction matrix by the given splitting lists gives the identity branching map from this packet to the pullback of the target packet. The [joint multiplicity argument](PacketDeterminationProof.md) gives the required bijection. Pull the full characters back along this bijection using `realizes_iff`. Their restriction is correct by the formula for the inclusion on representatives.

Finally [pair removal](PairRemoval.md) supplies a single GL factor. A self-dual factor gives an intertwining presentation, so compatibility from `AllParameters` supplies the marked induction. Otherwise use the normalized model and transfer data in `ResidualInput`, ECR2 at the target from `AllParameters`, and residual ECR2 by strict degree descent. The construction above gives the assigned decomposition in that model. `normalizedInductionOfSmaller` only requires `SmallerPackets` for this descent. The last step of `residualInduction` extracts these relations from `Below`.
