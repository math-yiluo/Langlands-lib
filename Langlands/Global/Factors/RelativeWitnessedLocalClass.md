# Local class comparison for two witnessed associated pairs

For two unitary irreducible relative Weil representations weakly associated to cuspidal
representations with unitary central characters, isomorphic supercuspidal components
of the same rank give equal continuous exact classes of the Weil restrictions at that place.
Both restrictions use the same characterized local Weil map.

The proof applies Henniart's Théorème 2.4 through `associatedSupercuspidalInduction`
with the irreducibility and admissibility from supercuspidality and forms the two
generators with `WitnessedGenerator.ofUnitaryInduction`. The local
isomorphism transports the second unitary support to the first representation.
Uniqueness of supercuspidal support identifies the two automorphic lattice elements.
The injective pole-pairing map identifies the Weil lattice elements, and the expansions
identify their images in the continuous exact Grothendieck group.
