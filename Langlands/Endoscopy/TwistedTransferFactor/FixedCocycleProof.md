# Proof of descent to a fixed torus

`fixedCocycle` proves [FixedCocycleStatement](FixedCocycle.md). The homomorphism on points commutes with the Galois action by associativity of composition. Given a fixed cocycle, lift each value by the range hypothesis. Applying the injective homomorphism on points verifies both the cocycle identity and uniqueness. Conversely any lift exhibits membership in the fixed subgroup.

Composition of the original cocycle with a left inverse to the injection gives the lifted function, so it is locally constant. The map on cohomology sends the lift to the given class by pointwise equality of representatives. A boundary witness in the smaller torus maps to a fixed witness in the larger torus. In the reverse direction lift a fixed witness using the range description, then check its boundary equation by injectivity.
