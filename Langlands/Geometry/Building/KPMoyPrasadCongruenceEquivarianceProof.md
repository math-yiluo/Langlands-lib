# Equivariance of the congruence Moy–Prasad comparison

`moyPrasadCongruenceEquivariance` proves the representative square and the subgroup
and Lie lattice image equalities at both depths in the integer-shift case of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1(2),
printed pp. 474–475. The proof uses the functoriality of Proposition A.5.19(3),
printed pp. 641–643, for the smooth depth models.

Over the maximal unramified field, first compose the automorphism with the
conjugation that matches the two split tori. Transport along the apartment
comparison and then undo the conjugation using point covariance. This gives
the image of the depth subgroup at every depth. The resulting equality of
integral points extends the generic isomorphism and its inverse to homomorphisms
of the chosen smooth depth models. Their differentials give inverse transports
of the Lie lattices.

In the representative square, taking the floor of \(r=r_0+n\), where
\(0\le r_0<1\), identifies \(n\) and then \(r_0\) in the two congruence data.
The same point transport extends the isomorphism between the two supplied
models at depth \(r_0\). Functoriality carries a Lie representative of the
unprojected congruence value to a representative of the transported value.
If the source representative differs from the specified vector by an element
of the depth-\(s\) lattice, its differential differs from the specified
transported vector by an element of the target depth-\(s\) lattice. This proves
equality after the two quotient projections.

Over the base field, the lift-transport premise applies to the chosen apartment
lift at both points. Subgroup transport over the maximal unramified field then
identifies the integral points of the base-changed models. Smooth homomorphism
extension over the base integers gives the subgroup and lattice images there.
For the square, extend the points and vectors to the maximal unramified field.
Naturality of scalar extension for points and differentials and compatibility
of both comparisons give equality of the extended classes. The smooth upstairs
depth-\(s\) model and the corresponding base-changed model have the same integral
points. The identity extends from the former to the latter, so their Lie lattices
give the inclusion needed to reflect membership of the difference back to the
base depth-\(s\) lattice.
