# The compact-type comparison for Harris summand cohomology

Fix a regular integral diagonal circle at the real places and an
irreducible algebraic coefficient. The source of the compact
intertwiners has an upper weight equal to the evaluation of the dual
coefficient highest weight plus the sum of the positive tangent weights.
The weight space at this bound is a line in degree \(n-1\) and vanishes
in the other degrees.

Let \(S\) be a subspace of the compact-finite vectors of a real
representation \(P\) that is stable under the compact action and the
complexified Lie action. `HarrisPacketSummandCompactTypeMatch` specifies
the input on the restriction of \(S\) to the unitary compact subgroup of
the matrix pair. It asks for an irreducible subrepresentation \(T\) of this
restriction with a weight line at the bound, an equivalent type in the
middle-degree source, and a weight strictly above the bound in every other
irreducible subrepresentation of the restriction.

The cohomology step assumes the following. The algebraic coefficient is on
a space \(W\) that is finite-dimensional over \(L\) and is irreducible
after extension to \(\mathbb{C}\). The real representation \(P\) and the
coefficient have opposite central characters. The representation \(P\) is
unitary on the norm-one group, and it has the infinitesimal character of
the dual coefficient. The diagonal exponents are pairwise distinct
integers within each place.

Under these hypotheses and the compact-type input the intertwiner bound forces vanishing outside degree
\(n-1\) and gives an upper bound of one in degree \(n-1\).
Semisimplicity gives a projection to the matching source type.
Composing with the equivalence and the inclusion into the summand
gives a nonzero intertwiner. The cohomology isomorphism transfers the
dimension formula to the relative cohomology of \(S\) with the
original compact and Lie actions.

A one-dimensional circle weight space in a semisimple source also
generates an irreducible type. Projection onto any proper invariant
subspace of the generated module preserves the weight line. The
projection either annihilates the generating vector, making the
subspace zero, or contains the generating vector in its image.

The compact-type input expresses the comparison used in Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, second edition, Chapter II, §§5.2–5.3. The
dimension calculation here is conditional on that input for the
actual compact restriction.
