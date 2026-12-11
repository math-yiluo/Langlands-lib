# Split characters of ordinary coinvariants in stages

In the argument of Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition,
Chapter IV, Lemma 3.4, a normalized exponent of the zero Levi combines
with the exponent on the split component of a standard parabolic.
`ParabolicPair.StandardFace.joinExponents` forms their sum on the
minimal split component by pulling back along the two complementary
projections. `ParabolicPair.StandardFace.joinExponents_add_rho` checks
the corresponding ordinary split character, using additivity of the
half-sums.

`GKModule.splitCoinvariantCharactersInStages` characterizes when a
linear map from the ordinary standard-parabolic coinvariants factors
through the minimal coinvariants with this character. On the first
quotient the map must kill the images of the zero Levi minimal
nilradical, and it must have the prescribed characters on the two
split actions. By `GKModule.parabolicCoinvariantsInStages`, killing
the nilradical images is exactly the condition for descent. The two
split actions on the quotient agree with the corresponding minimal
split directions on representatives. Restricting to either summand
recovers its character, and adding the actions recovers the full
minimal split character.
