# Normalized Weyl lifts on included coordinate intervals

A simple reflection inside an interval maps to the simple reflection
at the shifted position. Shifting a reduced word preserves its length
and gives a word for the extended permutation. The equality of
inversion counts proves that this word remains reduced.

The shifted word computes the signed Weyl matrix in the ambient group.
These statements involve only permutations and matrices.

`map_intervalWeylLift` is stated for two supplied extensions over the
same field \(F\): surjective homomorphisms \(p\) and \(q\) onto special
linear groups, each with central kernel, and one natural number \(e\)
that kills both kernels and has nonzero image in \(F\). A homomorphism
between the two total groups is given which commutes with the
projections over a coordinate insertion, and the insertion carries the
indicated interval of the source to the target interval in order. Under
these hypotheses the canonical root lifts of `powerMonomialLiftData`
(powers of lifts of transvections with parameter divided by \(e\))
are preserved on each simple Weyl factor. The braid relations then
identify the image of the normalized Weyl lift with the normalized lift
of the inserted permutation. The insertion may skip coordinates outside
the interval on which the permutation is supported.

This is a derived form of the reduced-word comparison used in Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*, §2, Lemma 2, printed p. 141
(PDF p. 11), and §3, Corollary 9, printed pp. 154–155 (PDF pp. 24–25).
The power normalization of the lifts requires the exponent condition
above, which is the hypothesis of §2, Lemma 1, printed p. 140
(PDF p. 10); the source's general abelian coefficient groups are not
covered.
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
