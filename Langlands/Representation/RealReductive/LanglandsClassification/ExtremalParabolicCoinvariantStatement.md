# Extremal parabolic coinvariants with tempered Levi quotients

In Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition, Chapter IV, Lemma 3.4
and Proposition 3.7, printed pp. 82–84, an extremal exponent determines a
parabolic and a quotient of the corresponding ordinary nilradical
coinvariants with tempered Levi data. The quotient map gives the evaluation
map for the embedding in parabolic induction in Lemma 3.4. The parabolic
used for the embedding is the opposite of the parabolic in the Langlands
data, as in Theorem 4.11, printed p. 87.

`ParabolicPair.HasParabolicCoinvariantMap` expresses compact and Lie
covariance for the zero Levi and split covariance with weight
\(\nu+\rho_Q\) on the ordinary quotient \(Y/\mathfrak n_QY\).
`ExtremalParabolicCoinvariantStatement` asks for a nonzero such map for
each irreducible admissible Harish-Chandra module of a group of inner
type. The target is the Harish-Chandra space of the irreducible tempered
Hilbert representation in the Langlands data. The exponent is in the
open positive chamber for \(P\), and the quotient uses \(Q=P^{\mathrm{opp}}\).
