# Complement to the group-like projection

Let $A$ be a commutative and cocommutative finite-dimensional Hopf algebra over a perfect field $k$ of prime characteristic $p$, and write $P$ for `groupLikeProjection`. The bialgebra endomorphism $Q$ defined by `complement` is the convolution product of the identity map and $P$ composed with the antipode. The antipode is a bialgebra map here by naturality applied to the counit and coproduct, the latter itself a bialgebra map by cocommutativity.

`complement_mul` proves $Q*P=\mathrm{id}$ on the underlying algebra maps. As $P$ fixes group-like elements and convolution on each such element is multiplication of its images, $Q(u)u=u$ for group-like $u$. Each $u$ is a unit, giving $Q(u)=1$.

For any bialgebra endomorphism of a commutative Hopf algebra over a field, `imageHopf` equips its image with a Hopf structure. The coproduct lands in the tensor square of the image by factoring the tensor map through the corestriction, and antipode naturality gives stability under the antipode. The associated bialgebra maps `imageInclusion` and `imageMap` factor the original map.

Over an algebraically closed field, `complement_dual_nil` shows that every functional on $Q(A)$ vanishing at $1$ is convolution nilpotent. Indeed its pullback by the surjection $A\to Q(A)$ vanishes on all group-like elements, so `nilpotent_of_groupLike` applies. The dual map is injective by surjectivity. This gives the nilpotence hypothesis for reconstruction of the complementary part by primitive covectors.
