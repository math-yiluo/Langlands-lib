# Finite vectors of the rank-two induced action

Assume the distinguished real place is the only one. Fix an antitone integral
weight for the holomorphic tensor model and a reindexing `eI` of the real places.
The compact-finite part of `harrisSignedInducedAction` carries an action of the
pair `harrisUnitaryStabilizerPair`.

The compact subgroup acts in each induced coordinate through the compact
subgroup of the unitary model. The first map reindexes the real places and
the second also conjugates by the exchange similitude. Both maps are
isomorphisms, so the two coordinate orbits span the same spaces as the
compact orbits of the tensor action. The finite-vector equivalence of
`HarrisInducedFiniteVectors` therefore identifies the finite part of the
induced action with two copies of the tensor finite part.

`harrisSignedInducedLie` transports the two reindexed Lie actions along
this equivalence. The second Lie action also uses exchange conjugation.
The Harish-Chandra module axioms follow by transporting the tensor axioms
through these maps and taking the product. For admissibility, a continuous
finite-dimensional representation of the norm-one compact subgroup is
composed with the inverse of each compact isomorphism. The resulting
intertwiner spaces are finite-dimensional by tensor admissibility, so the
induced intertwiner space is finite-dimensional as well.

`hasDerivAt_harrisSignedInducedAction` gives the strong derivative at zero along
the exponential of a real direction in the kernel of the Lie multiplier.
The unitary chart carries this curve to the unitary exponential of the
reindexed direction. The two tensor derivatives, along
that curve and its exchange conjugate, give the strong derivative on the
Hilbert product. `harrisSignedInducedLift_first` identifies the action of
each element of the enveloping algebra on the first coordinate with the
reindexed tensor action. This coordinate projection is surjective.
