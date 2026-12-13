# The constituent detected by a compact open fixed line

`IsIwasawa.finrank_fixedVectors_principalSeries` and
`IsIwasawa.exists_unique_sphericalConstituent` give the fixed line and the
unique irreducible spherical subquotient of an unramified principal series.
For the spherical constituent and its chamber descriptions see J.-P. Labesse,
*Fonctions élémentaires et lemme fondamental pour le changement de base
stable*, Duke Math. J. 61 (1990), §4, Propositions 6 and 8, pp. 523–525.
The results here do not require a chamber condition. They give a quotient
of the subrepresentation spanned by the translates of the fixed line.

Evaluation at the identity detects every nonzero fixed vector by Iwasawa
decomposition. Subtracting the appropriate multiple of the normalized
spherical vector gives the dimension assertion.

The remaining argument applies to any smooth complex representation with a
one-dimensional space of compact open fixed vectors. `sphericalSpan` is the
span of all translates of that space. A nonzero fixed vector generates
this subrepresentation, so it has a maximal proper subrepresentation.
The corresponding quotient is irreducible and the generating fixed vector
survives. Compact open fixed vectors lift under surjections, so its fixed
space has dimension one.

For uniqueness, apply the irreducible subquotient dichotomy first to the
spherical span and then to its maximal proper subrepresentation. The quotient
by the spherical span has zero fixed space by lifting, and the maximal proper
subrepresentation has zero fixed space by generation. Neither can have a
subquotient with a nonzero fixed vector. Any spherical irreducible
subquotient thus occurs in the irreducible quotient constructed above and
is isomorphic to it.
