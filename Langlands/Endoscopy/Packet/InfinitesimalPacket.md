# Packet correction from infinitesimal Weil constituents

This specializes the pairing construction in AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §5.1 and Theorem 5.4.1, to families of positive-dimensional GL Arthur classes over the Weil subgroup of a quadratic extension of $p$-adic fields. It relates the exponent in Corollary 4.4.5 to the tempered case of the expanded product calculation in Corollary 4.5.3.

`arthurFamily` uses equality of the dimension and the Arthur conjugacy class together as the occurrence equivalence relation. It gives a component presentation for use when the supplied list indexes the good summands. The involution exchanging the two $\mathrm{SL}_2$ factors on classes is injective, so it leaves the presentation unchanged. Isomorphic occurrences have the same multiset of infinitesimal Jordan–Hölder classes by equality of the dimension-indexed classes.

`infinitesimalPacket` uses those multisets and the conjugate-dual involution to correct a given paired packet on the full quotient. Lift independence follows from lift independence on irreducible classes. At a vector that is zero on the positive side of a partition and one on its negative side, the new pairing is the old one times $(-1)^{|\mathrm{pairOverlap}|}$. Under common parity, `infinitesimalPacket_ratio` cancels the original character value, a unit, and uses `infinitesimalPairs_split` to give the exponent as the integer difference

$$r(Y)-r(Y_+)-r(Y_-).$$

For tempered classes of common parity, `infinitesimalPacket_continuation` identifies this ratio of pairings with the continued value of the signed product between the two sides, using `signedCrossProduct_tempered`.

The results compute the pairing of the constructed packet for any supplied map of representation labels. The assignment of the original packet, the realization of Aubert duality on the labels, the irreducibility and good parity requirements of the decomposition in the application, and the distributional character relations are separate from these calculations.
