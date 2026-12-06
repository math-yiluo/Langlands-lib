# Compatibility of quasi-split scalar extension with unramified descent

`quasiSplitUnramifiedDescentCompatibility` proves
`QuasiSplitUnramifiedDescentCompatibilityStatement`. For the supplied descent
embeddings, it compares the scalar extension of §7.9.2 with the fixed-locus
construction at the start of §7.11 in Kaletha and Prasad, *Bruhat–Tits Theory:
A New Approach*. The vertical valuation restrictions have index one. The
supplied descent charts have the natural cocharacter linear parts and satisfy
invariance on restricted characters.

The proof embeds the two supplied splitting fields in a common extension that
is Galois over `k` and finite over `K` and `L`. In this field the valuation
normalizations give matching products of ramification factors. The linear
parts and restricted-character invariance of the charts, together with the
equivariance of the descent embeddings, show that the vertical composites
satisfy the defining properties of Galois scalar extension. The factorization
of each finite separable scalar extension then gives its commutativity with
these lifts in the corresponding split apartment.

The based comparisons identify the two upper paths by compatibility of the
tower isomorphisms on the ambient group and on the centralizer tori. Cancelling
the injective lift of the lower-right building gives the stated equality
with its specified building comparison.
