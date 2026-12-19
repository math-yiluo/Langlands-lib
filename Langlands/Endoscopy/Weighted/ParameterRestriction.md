# Restricting the ambient roots in a regular Levi quotient

The model for `ParameterRestriction` is the top arrow of diagram (1) in
Waldspurger, *Changement de caractéristique et intégrales orbitales
pondérées*, §8.4, p. 1814. The Levi is $M'$ throughout. Regularity
for $G$ implies regularity for $G(s')$. In the notation of this module
the ambient datum is `D` and the smaller system is `H`. The identification
`e` takes characters for `H` to characters for `D`, so the toral vector
on the smaller system is $X\circ e$. The hypotheses only record the
features needed for this arrow. They include the identification of the
two Levi Weyl groups on characters and compatibility of the actions
up to a Levi Weyl element.

`orbit_eq_iff` transports each witness for equality of orbits across
the lattice identification, in both directions. For `fixed`, take
an arbitrary representative in the target orbit, pull it back along
the inverse lattice identification, and use fixedness of the source
orbit. The two Galois transformations of this representative differ
by the Weyl element in `action`. This gives `map` on rational regular
parameters. It is injective by `orbit_eq_iff`. The set of all character
values is unchanged, so `integral_iff` holds in both directions.

For the bottom arrow compare Waldspurger, *Endoscopie et changement de
caractéristique*, Lemma 8.3.1, pp. 67–68. `label_eq` starts with two
parameters having the same stable label, possibly over different local
fields with a common residue field. Choose a single list in this orbit.
`RegularParameter.HasLabel.representative` moves each tame point by
a Levi Weyl element to realize that list. After precomposition with `e`,
`RegularParameter.HasLabel.at_point` reads each restricted label at the
specified point, using injectivity of the inclusion of the tame field.
`HasToralLabel.restrict_eq` then gives equality of the new lists when
the Weyl order of `H` is invertible in the algebraic residue field.

`labelMap` chooses a preimage under a surjective regular labelling over
one field and labels its restriction. For labellings satisfying
`IsRegularLabelling` and under the same Weyl order hypothesis, `commutes`
gives the square over any other field with the same residue data.
Surjectivity gives `labelMap_eq`, independence of the initial choice of
field and labellings. `labelMap_inPiece_iff` transports the depth-zero
condition through the integral test.
