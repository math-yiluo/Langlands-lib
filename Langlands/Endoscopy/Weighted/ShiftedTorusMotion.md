# Rational stabilizer transport modulo the covering Levi

In the covering comparison of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.4, pp. 144–146, the index of a projected
compact subgroup enters the measure calculation. This module derives a
way to compare those projections for rational representatives in a
single shifted stable class, as used in §5.3, p. 151.

`ProjectedEquiv` is an isomorphism of topological groups between two
subgroups of a group \(G\), compatible with a fixed homomorphism \(q\)
on \(G\). Such identifications compose and invert. The construction
`ambient` passes through an embedded subgroup containing both ambient
stabilizers, using their inverse images there. The image of a compact
subgroup under the identification is compact. Applying maximality in
each direction gives `compact_eq`, equality of the two projected
largest compact subgroups.

For `ShiftedClass`, the bijection of stable loci gives a geometric
transporter upstairs. Naturality of the adjoint action and centrality
of the shift show that its image carries the shifted base point to the
chosen representative. The torus coordinates of the given orbit factor
ensure commutativity of the lower geometric stabilizer. Applying
`StableTorusMotion.stabilizerEquiv` gives a continuous
isomorphism over the base field. By `stable_lift`, the translated
element differs from the original one by a rational image of the
covering Levi. Hence their projections agree whenever \(q\) kills
that image. `projected_equiv` compares any two representatives by
passing through the shifted base point. No choice of measures is
needed for this argument.
