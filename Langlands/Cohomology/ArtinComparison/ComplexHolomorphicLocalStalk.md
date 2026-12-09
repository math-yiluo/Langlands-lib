# Local rings of holomorphic germs

A scalar holomorphic germ at a complex point is a unit exactly when its
value at the point is nonzero. Any unit maps to a unit under point
evaluation. For the converse, choose a section representing the germ.
By continuity of a local analytic representative, one can shrink its
domain around the point so that the section takes only nonzero values.
The pointwise reciprocal is holomorphic there, since near each point it
is represented by the reciprocal of an analytic representative.
The germ of this reciprocal is the inverse.

Point evaluation to \(\mathbb C\) therefore reflects units, so its
domain is a local ring. `ComplexHolomorphicStalkIsLocalStatement`
expresses locality for the ring stalk used by the stalk functor on
holomorphic modules. The ring equivalence
`SemilinearStalk.commStalkRingEquiv` transfers locality from the stalk of
the commutative-ring-valued presheaf.

This criterion places the germ of a local equation of a hyperplane through
the point in the maximal ideal, as in the Nakayama step of the proof of
Serre's Lemme 8 in *Géométrie algébrique et géométrie analytique*, n° 16.
