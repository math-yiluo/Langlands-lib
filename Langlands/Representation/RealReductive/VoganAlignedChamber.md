# Restricting the cuspidal chamber to the theta-stable Levi

For a parabolic pair `P` whose split part equals that of the character datum,
`alignedPair` is a minimal parabolic pair in the theta-stable Levi with the
same split part and regular element as `P`. The split part is available there
by `initialPair_splitPart`. The regularity implication restricts to the
smaller Lie algebra because the Levi Lie algebra lies in the ambient one.
Minimality is `splitPair_minimal`.

The commutator definition shows that a restricted root space in the Levi is
the intersection of the corresponding ambient space with its Lie algebra.
Thus Levi roots are ambient roots, and positivity is preserved by the choice
of the same regular element. The nilradical in the Levi consequently lies
in the ambient real nilradical.

`alignedCompactMap` restricts the ambient inclusion to the zero Levi subgroup
of this pair using its image description as the compact Cartan. Pulling the
compact inducing character back by this map gives `alignedCharacter`. The
root geometry, compact character and derived Lie algebra identities for the
theta-stable parabolic, together with the maximality and zero Levi properties
of the split pair, give `alignedPair_data`. Its chamber inequalities are
inherited from `P` because both pairs have the same split space and trace
pairing.

`CuspidalInductionStages.aligned_data` applies this construction to the full
parabolic with its given exponent. It uses `full_hasSplitExponent` and
`full_nonpositive`. This provides compatible choices for the two induction
procedures also when some of the real pairings vanish.
