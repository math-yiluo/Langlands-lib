# Stable restriction and empty matching loci

For a real K-space, the image condition in Mœglin–Waldspurger, volume 1, I.4.11, pp. 95–96, includes vanishing of restrictions to irrelevant Levis. This module proves the vanishing from a geometric condition on matching loci. It uses fixed measures and the stable comparison for constant terms from I.3.1.

`RealStable.ClosedZeros` requires the zero set of every normalized stable orbital integral to be closed on the regular indices. Continuity implies this hypothesis. Applying the hypothesis to a difference of representatives shows that a dense set of evaluations separates the stable quotient.

A `LeviTerm` consists of the auxiliary test integral with its comparison on compatible transversals, Iwasawa normalization and coherence of ambient measures. A lower and an upper regular point are `Linked` when the inclusion matches them and the two families of rational orbits admit the stable class comparison. Transport of representatives gives the evaluation identity for the chosen stable forms. If lower indices in such pairs are dense and the lower stable forms satisfy `ClosedZeros`, the identity descends the test integral to `LeviTerm.restrict`. No source Levi is needed for this construction.

`emptyRows` consists of lower regular indices linked to a common ambient norm row whose rational norm locus is empty in every component. If these lower indices are dense, each summand of the transfer row vanishes on a suitable upper lift. The evaluation identity and separation on this dense set give `LeviTerm.irrelevant` for any map satisfying the prescribed K-space transfer rows. Density of these empty rows is an explicit hypothesis here.
