# Inverse normalized families on the original parameter space

This is a step in the comparison of the inductions for fixed cells of AGIKMS §4.3, pp. 84–86. The normalized operator for an inverse permutation is defined on the reordered parameters and has a twice-reordered target. To specialize in the same parameter space one needs to identify both explicitly.

For the inverse permutation, `CompactVariation.opposite` pulls the rational presentation back along the parameter permutation by the integral affine restriction construction. Its denominator and value are exactly the original denominator and value evaluated at the permuted point. `restore` transports the twice-permuted target through the equation $\sigma^{-1}\sigma=1$, giving `backward`.

`backward_inverse` applies to irreducible admissible inducing blocks and normalized presentations for the same additive character and self-dual measure. At a common regular point the normalized cocycle identifies the composite with a value for the identity permutation. The identity numerator formula and transport give the left inverse. Bijectivity of the forward value follows from inverse holomorphy, with the second holomorphy condition obtained by transporting the forward presentation. Surjectivity now gives the right inverse. No unitarity assumption on the blocks enters this argument.
