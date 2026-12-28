# Pure unipotent lifts and their full conjugacy classes

The change of central extension in Arthur, *A stable trace formula II*,
§2, leads to a question about the rational support of the geometric
expansion. This module proves the following group-theoretic facts used
at the identity part. The conjugacy relation here is full conjugacy in
a component, before quotienting by a central character.

For a `CentralExtension` in characteristic zero, projection gives the
equivalence `unipotents` on each pair of corresponding components.
Two lifts differ by an element of the central torus. If both lifts are
unipotent, uniqueness of the semisimple part forces this translation to
be trivial. For existence, take a rational lift by surjectivity of the
component quotient and apply `Component.unipotentFactor`. Functoriality
of this factor shows that its image is the given unipotent. A conjugator
in the quotient can also be lifted, so injectivity on unipotents gives
`unipotent_isConj_iff`.

Over a number field `rationalUnipotent_isConj_iff` first transports
the diagonal tuples along the equality of the localized component
indices. Local conjugators lift place by place and assemble into a
conjugator in the product. The converse follows by applying the product
homomorphism. Thus `unipotentIndices` identifies the full classes at
the given finite set of places represented by rational unipotents in
each fixed global component. Surjectivity uses a single rational lift
of a representative. No realization of arbitrary local tuples by
rational points or comparison of orbital measures is needed here.
