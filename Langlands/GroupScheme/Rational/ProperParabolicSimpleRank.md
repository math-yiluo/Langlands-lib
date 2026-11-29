# Simple-rank bound inside a proper parabolic

`ProperParabolicSimpleRankStatement` concerns a connected reductive group
\(H\) included as a closed subgroup of a connected reductive group \(G\)
over an algebraically closed field, with split pinnings of both groups.
Suppose the image of \(H\) is contained in the image of a proper parabolic
of \(G\) on every scheme test. The number of simple roots of \(H\) is then
less than the Lie dimension of a maximal torus of \(G\).

In the proof `properParabolicSimpleRank`, if the number of simple roots of
\(H\) reaches the ambient torus dimension, the pinned torus of \(H\) is
already maximal in \(G\). It lies in the parabolic, so the parabolic is
defined by a cocharacter of that torus. The cocharacter is nonzero because
the parabolic is proper. Every root of \(H\) and its negative have nonnegative
pairing with the cocharacter by the subgroup root comparison and the
nonnegative weight description of the parabolic. Their pairings are therefore
zero. Perfectness of the torus pairing supplies another character with
nonzero pairing. Adjoining it to the simple roots of \(H\) preserves linear
independence and gives a family larger than the character lattice rank,
a contradiction.

This is the strict bound on the derived rank used in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.8, Lemma 6.32, printed
pp. 380–381. The proof uses the root spaces of a parabolic containing the
pinned torus.
