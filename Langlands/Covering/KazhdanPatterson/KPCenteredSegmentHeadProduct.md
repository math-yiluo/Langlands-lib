# Products of centered segment heads on one cuspidal line

`KPSegment.twiceMidpoint` is the sum of the initial and final integer coordinates
of a segment. For two intervals on a common cuspidal base, equality of these
sums gives equality of the average real determinant exponents.

`isIrreducible_centeredSegmentHeadPair` proves that every realized product of
the two heads is irreducible when their midpoints agree and the first interval
ends strictly before the second. It takes the Jacquet induction support criterion
and the comparison of tensor factors for the Hilbert-pairing family as inputs.

Choose a real determinant twist making the base central character unitary.
Subtracting the common average exponent gives one twist that makes both heads
unitarizable. The heads are admissible, and a real determinant twist preserves
admissibility. The final weak class of the second interval is absent from the
first by injectivity of integer coordinates on the common cuspidal line.
The Jacquet head avoidance criterion then supplies uniform multiplicity one.
The common-twist irreducibility criterion combines this count with unitarity.

The proof uses the centered-segment argument of Lapid and Mínguez,
*On parabolic induction on inner forms of the general linear group over a
non-archimedean local field*, Appendix A, Lemma A.4, manuscript p. 47.
Here the unitarizing exponents and the Jacquet count use the covered segment
and tensor formulas. [doi:10.1007/s00029-016-0281-7](https://doi.org/10.1007/s00029-016-0281-7)
