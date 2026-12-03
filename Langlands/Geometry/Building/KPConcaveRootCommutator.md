# Concavity and commutators of root filtrations

The proof of Kaletha–Prasad Lemma 7.3.2(2) extends binary concavity to nonempty sums of roots whose sum is a root or zero. The Lean proof works in the rational span of the relative roots, with its finite crystallographic root pairing. If the total is a root, its coroot pairs positively with some summand, since it pairs to two with the total. The root-difference lemma then allows that summand to be removed. For a zero total the remaining sum is the negative of the summand. Induction on the multiset gives the depth inequality. The injective rationalization of the character lattice transports this inequality to a sum with multiplicities `p` and `q`.

For `depthFiltration_commutator_le`, a nonidentity input has a finite real valuation `t` with `f(a) ≤ ord t`. This includes the strict case because membership forces the valuation to exceed the real part of `f(a)`. An infinite input depth leaves only the identity. Applying V3 to the two real valuations gives the ordinary bound at `p * r + q * s`. The concavity inequality compares each such depth with the target `f(p • a + q • b)`.

The source is Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition 6.1.2 (V3) and Lemmas 7.3.2(2) and 7.3.11(1), with the augmented depths of their *Corrections and additions* of 1 November 2024, §1.6.
