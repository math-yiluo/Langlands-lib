# Upper field universe transport for the cyclic induction fundamental lemma

`CyclicInductionFundamentalLemmaUniverseStatement` changes the universe of
the upper p-adic field in `CyclicInductionFundamentalLemmaStatement` while
keeping the lower field universe fixed. The comparison remains the
spherical fundamental lemma in Henniart–Herb, §7.8, with the cyclic
unramified hypotheses, the rank bound and the normalized Haar measures.

A p-adic field is a finite-dimensional vector space over the universe-zero
field `Padic p`. The proof uses `padicField_small` to realize the upper
field in the universe at which the fundamental lemma is assumed. The
algebra equivalence preserves the norm subgroup, ramification index and
residue-normalized absolute value. It conjugates the generator, transports
the basis and preserves the eigenvector equation.

Precomposition with the inverse matrix isomorphism gives the spherical
Hecke homomorphism in the model. The same precomposition carries standard
Hecke elements to standard Hecke elements and preserves the Haar
normalization. A Satake character of the model therefore gives a Satake
character of the original field with the same eigenvalues. The defining
Euler polynomial condition for induction applies to this character. The
fundamental lemma in the model followed by
`areKappaMatching_pullbackUpper` gives the original comparison. This
pullback is the fixed-lower-field specialization of
`cyclicInductionMatchingRingEquiv`.
