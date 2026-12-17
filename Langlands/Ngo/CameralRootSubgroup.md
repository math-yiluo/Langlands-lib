# The subgroup carried by the geometric root locus

This is the representability step for the twisted form of Ngô's Lemma 2.4.6, using the geometric condition of Definition 2.4.5 and the functors of `CameralTwistedFixed` and `CameralTwistedRoot`.

`GoodAt` tests a geometric point of the twisted fixed group in outer frames. A map to the group determines the parameter and the map to the underlying base, as `goodAt_iff` verifies. By `reframe_mem_iff`, membership of the evaluation of a section in the root families for **any** auxiliary torsor is exactly `GoodAt` at every geometric point of the test. `Good` tests the point also after every further geometric pullback. Requiring this at every geometric point gives the same condition by composition and the identity map.

Suppose an open $U$ detects `Good`. Every ordinary point lifts to a geometric point, so the condition on an arbitrary section is inclusion of its image in $U$. This gives a subgroup functor by taking the inverse image of the subgroup of root families on each test. The image criterion proves stability under restriction. The open immersion of $U$ represents this subgroup functor by its universal lifting property.

`subgroup` applies the representability transfer of `Langlands.GroupScheme.RepresentabilityTransfer`. The resulting homomorphism has the given immersion as underlying morphism, so its source is commutative. An affine inclusion makes its structure morphism affine by composition with that of the fixed group. Finally `of_mono` uses bijectivity of the ambient evaluation in every frame system and monicity of the inclusion. The image is exactly the root families by the same test-independent description of membership.
