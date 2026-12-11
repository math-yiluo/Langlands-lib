# The half-sum of roots in standard position

The comparison of exponents in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition, Chapter IV, Lemma 3.4, uses the half-sum normalization for the
minimal parabolic, the standard parabolic, and the minimal parabolic of
its zero Levi.

`ParabolicPair.StandardFace.rhoInStages` expresses the first half-sum as
the sum of the other two, pulled back by the split projections. The
proof uses the nilradical sum from
`ParabolicPair.StandardFace.nilradical_sup_zeroLevi`. The summands are
disjoint since the regular element of the larger parabolic acts with
positive weights on its nilradical and acts trivially on the zero Levi.
The trace on the direct sum therefore adds. On the zero Levi summand
the split projection to the larger parabolic acts trivially, so its
complementary projection determines the trace there.
