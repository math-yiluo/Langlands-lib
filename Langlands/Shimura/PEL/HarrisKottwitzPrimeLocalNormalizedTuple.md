# The tuple on a normalized Harris lattice realization

Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties* (2008), Proposition 1.4.3.3, constructs an integral representative of a prime-to-\(p\) isogeny class from its adelic lattice and a normalized polarization. The corresponding change of representatives in Kottwitz, *Points on Some Shimura Varieties over Finite Fields* (1992), §5, preserves the determinant condition on the Lie module.

The Lean construction transports the Lie action by the localized Lie functor. The resulting isomorphism preserves the determinant polynomial in every finite free chart. Localized dualization reverses composition, so the Rosati equation also transports along the realizing isomorphism and is preserved by scaling the polarization. Localizing the actual integer-order action recovers the transported action. `NormalizedPolarization.tuple` assembles these data, and `NormalizedPolarization.tupleIso` gives the prime-to-\(p\) isomorphism to the original tuple.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
