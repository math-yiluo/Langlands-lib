# The real centered pair swap off the lattice

`realCenteredPairOffLatticeSwap` supplies a surjective intertwiner from the reversed real centered product to the original product whenever the real endpoint differences are off the lattice of the pair's discrete series. It gives the surjection needed in the off-lattice part of the unlinked-product argument of Mœglin–Waldspurger I.7.

The off-lattice condition is preserved by exchanging the two labels. It is also preserved by reflecting the centers as \(x_i\mapsto-\overline{x_i}\). Reflection interchanges lower and upper endpoints after negation, and the difference between the two lengths contributes an integer to the lattice test.

Both orders of the coarse product are quotients of the same decreasing fine induction. Applying the quotient construction to the reflected data and taking the Hermitian transpose embeds the original coarse product in the reversed fine induction. The composite from the decreasing fine induction to that reversed induction kills every proper invariant submodule by `reverseInducedKernel`. In particular, it kills the kernel of the quotient onto the swapped coarse product, which is proper by nonvanishing of the normalized segment reversal. Since the embedding is injective, the quotient onto the original coarse product factors through the swapped one. The factor is the claimed surjection.
