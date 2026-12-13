# Transport from the generic split torus

The filtration in W. Casselman, *The unramified principal series of p-adic groups I. The spherical function*, Compositio Math. 40 (1980), §1, pp. 389–391, uses roots of the chosen maximal split torus. This module supplies the identifications needed to compute with those same roots on an integral model.

An `Extension` records an integral split torus, its closed embedding, and an isomorphism identifying its generic embedding with the given one. Existence follows from `exists_split_extension`. Maximality on the generic fibre transports across the isomorphism. The Henselian comparison for reductive models then yields maximality of the split torus on the residue fibre.

`char` and `cochar` invert transport along the generic identification and the split lattice base change equivalences. The lattice pairing is unchanged. Transport of relative roots along the commuting square preserves membership, and transport of root subgroup functors gives `subgroup_eq` because the map on the ambient generic group is the identity. `generic_cochar` identifies the composite cocharacter in that group. These are internal compatibility lemmas for the integral computations.
