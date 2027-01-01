# Components over the field of a twist cycle

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 377–379, pass from a cycle of simple factors to its
field of definition and count the mutually orthogonal copies in the cycle.
`DescentCopiesStatement` formulates the part of this argument on the two
pinned diagrams. It applies to a `Triple G B` over a field `F` and any
[reduction](DescentStrict.md) of the component of a simple vertex `i` of
`B`. The reduction already includes the containment of stabilizers.

`componentSet i` is the set of simple root indices in the component.
`signedComponent i` uses the nonzero pairings against these simple coroots
to detect both signs of every root of the component. Each set is independent
of the vertex used to designate the component. The stabilizer `fixer i`
preserves the whole set `componentSet i` and may permute its vertices.

Write \(U\) for this stabilizer and \(V\) for the stabilizer of the chosen
cycle. `copyOrbit R` is the orbit of `componentSet i` under \(V\). Its
cardinality is asserted to equal `R.copies`, the relative index \([V:U]\).
`Copies T R` enumerates this orbit without repetition and chooses a
representative in \(V\) for each member. `Copies.index` transports each
simple root by this representative. The statement requires these indices
to be simple and jointly distinct, with unchanged coroot scales. Their
pairings in the second diagram and those of their images under `T.τ` in
the first diagram are the respective original Cartan matrices within each
copy and zero between copies.

This is a derived statement. The count uses orbit–stabilizer for the
subgroup action. The geometry on the diagrams comes from the rational
chambers and Galois compatibility of `Triple`, together with orthogonality
of distinct components. The statement leaves the realization in an
ambient root system and the construction of `Reduction` separate. This
module gives no proof of the statement.
