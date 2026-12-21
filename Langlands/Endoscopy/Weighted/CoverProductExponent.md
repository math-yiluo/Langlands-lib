# A kernel exponent on the integral product

`IntegralIsogeny.Killed` expresses a power identity on every generalized point in the kernel of a homomorphism. Its descent lemma tests the identity on the universal kernel point. It suffices that the chosen base change detect equality of maps from the kernel to the source.

`generic_killed` treats a central product isogeny with first factor a closed central embedding and second factor semisimple. Pass to an algebraic closure. The projection of the kernel to the semisimple group is central by `mem_center_tensor_iff`. The exponent from `center_exponent` kills this projection and therefore also the first component by the kernel equation and injectivity of the first embedding. The power identity descends along the faithfully flat field extension. The prime bound is unchanged by invariance of Lie dimension.

`integral_killed` transfers the generic identity to the integral product. Base change of a product homomorphism is multiplication after the canonical product isomorphism. The two compatibility squares identify this multiplication with the generic product after transporting source and target by the model isomorphisms. The integral kernel is flat by pullback from the isogeny. Its maps to the separated source are determined generically by `AbelianScheme.genericFibre_map_injective`, so the descent lemma applies.
