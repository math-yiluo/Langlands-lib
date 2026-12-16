# Derived induction at fixed kernel character

Suppose a module $F$ of a split extension models its kernel directions, with a linear equivalence from the carrier of $F$ to the kernel parameter space. Assume these directions and a prescribed kernel character give `ScalarDirections F`. For the inverse image along a geometric map $i$, `pullDirections` uses the same parameter with first coordinate zero and second coordinate the original Lie direction. The coordinatewise adjoint actions and the original scalar invariance verify the required identities.

`derived_kernelCharacter` applies scalar preservation to the map out of the pullback. The two families of directions and weights agree along it. Surjectivity of the parameter equivalence recovers the scalar identity on every kernel direction. Consequently `derived_pull_iff` tests a derived value between modules of this same kernel character on the sections. The forward implication restricts the witnessed complexes. The reverse uses `derived_of_section`, with the required character of arbitrary derived outputs now supplied by the preservation theorem.

This comparison is designed for passing from induction in a Levi to induction of a coefficient with a prescribed split shift and trivial nilpotent action.
