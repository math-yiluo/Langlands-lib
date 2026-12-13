# Spherical orbital slices on the multiplier

When the Levi has no middle block, `baseMultiplierTest` and `upperMultiplierTest` are finite linear combinations of double coset indicators on the two multiplier groups. Their coefficients are `baseMultiplierWeights` and `upperMultiplierWeights` for the supplied leading functionals.

For leading orbital functionals and a regular reference, `ordinaryMultiplier_slice` and `twistedMultiplier_slice` compute the slices of the original spherical combinations, including the normalization of the orbit centralizer. The ambient reference is assumed to be a scalar times the product of the leading reference and a sigma-finite measure on base units. On the last factor the ordinary transport gives this measure itself, while the twisted transport gives its image under scalar extension. The identities follow by applying the Library's spherical slice formula to the product transport, leading evaluation and double coset identities.
