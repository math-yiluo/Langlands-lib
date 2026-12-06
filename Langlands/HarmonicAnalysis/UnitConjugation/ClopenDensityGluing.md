# Gluing regular orbital density on clopen conjugation domains

Cutting off a Schwartz–Bruhat function by a clopen conjugation-invariant
subset preserves regular orbital vanishing. On each regular orbit the
cutoff either leaves the function unchanged or vanishes identically, so
its orbital integral has the corresponding value for the same quotient
measure.

`clopenDensityGluing` uses this observation to pass from local vanishing
to vanishing on a whole test function. Suppose each point of the support
of a test with vanishing regular orbital integrals belongs to a clopen
invariant domain where the given distribution annihilates all such tests
supported there. Compactness gives a finite cover of the support by
these domains. At each step the proof splits the test into its cutoff
on one domain and its cutoff on the complementary domain. The former
is killed by the local hypothesis and the latter is supported in the
remaining domains. Induction gives the claimed vanishing.

`clopenDensityGluing_of_cutoffs` makes the finite-cover argument
available for any predicate on tests preserved by cutoff to each
chosen clopen set and its complement. The regular orbital case
supplies this closure using conjugation invariance of the sets.

This is the clopen gluing argument in Harish-Chandra, *Admissible
invariant distributions on reductive p-adic groups* (AMS, 1999),
Corollary 3.10, printed p. 25, for the unit group of a finite-dimensional
algebra. The field and algebra universes are independent.
