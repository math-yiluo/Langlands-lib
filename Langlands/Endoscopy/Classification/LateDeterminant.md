# The determinant on the ordinary tower

`LateDeterminantStatement` is a compatibility result for the ordinary
orthogonal and symplectic cases of the globalization in Arthur, Proposition
7.2.1 (pp. 396–400), and the supplementary sum following (7.2.9) on p. 401.
The latter adds another copy of one of the original simple summands.
The calculation applies to any choice of summand.

Fix an assembly of simple lifts and finite data on the same places, and
assume `FiniteData.Tests`. Write $m_j$ for the Arthur length of parent $j$
and $\omega_j$ for its cuspidal central character. Write
$\delta=\prod_j\omega_j^{m_j}$. At the distinguished place and at each
auxiliary place, pull the local component of $\delta$ back by the supplied
reciprocity map. The result is `Index.weilDiscriminant` of that place's
key. This is the given quadratic character for a nonsplit even orthogonal
index and the trivial character for the other ordinary indices. The
unitary case is excluded.

The supplementary character `Central.added` is
$\omega_j^{m_j}\delta$. Its square is trivial. At the same places its
pullback is the above discriminant times the Weil determinant of the entire
localized block of $j$, including the Arthur factor. At an auxiliary place
that block may split into several local occurrences.

This formulation derives the local comparisons from the table presentations,
the parent trace identities and the finite character tests. The Weil action
on the Arthur factor is trivial, so each parent determinant occurs with
exponent $m_j$. These identities concern the supplied local maps. They do
not construct the cuspidal lifts, establish reciprocity, or choose a dual
group for the supplementary sum.
