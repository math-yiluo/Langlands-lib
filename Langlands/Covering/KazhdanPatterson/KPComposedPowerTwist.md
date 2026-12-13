# Postcomposition of block determinant powers

This generalizes `IsGenuineMetaplecticTensorProduct.blockRealPowerTwist` in
`MetaplecticTensorProductRealTwist`. Let $a_i$ be real exponents and $u$ any
endomorphism of the multiplicative group of nonzero complex numbers.
`coveredLeviBlockComposedPowerTwist` twists the covered Levi by
$u(\prod_i |\det g_i|^{a_i})$. `kpBlockComposedPowerTwist` uses
$u(|\det g_i|^{a_i})$ on the individual blocks. The new characters are
trivial on the coefficients and have open kernel because the original open
kernel lies in the new kernel. This allows even discontinuous $u$, in
particular abstract characters into the circle followed by its inclusion.

`IsGenuineMetaplecticTensorProduct.blockComposedPowerTwist` proves that the
Levi twist is a metaplectic tensor product of the twisted factors, with its
central character multiplied by the restriction of the twisting character.
Twisting preserves irreducibility. For the tensor condition, lift a member
of the covered Levi power subgroup to the product of the block preimages.
The determinant characters agree there by multiplicativity of $u$. On pure
tensors the individual scalars pull out as their product, and linearity gives
the general action formula. Consequently the original nonzero intertwiner
still intertwines the twisted actions.
