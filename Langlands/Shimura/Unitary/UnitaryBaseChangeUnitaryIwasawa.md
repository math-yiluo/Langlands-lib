# Iwasawa exponents for the unitary group

Fix a standard chart at a rational prime \(p\) unramified in the CM field \(K\), so that \(p\) is a uniformizer in each completion \(K_w\) above it. The unitary chart valuation takes values in the cocharacters of multiplier exponent zero. Projecting to the matrix exponents gives `unitaryIwasawaExponents`. This uses the torus quotient in the Iwasawa decomposition of Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §3.5, printed p. 140, and §4.2, printed p. 146.

The proof transports the zero slice of `chartUnipotentStatement` to the unitary coset space. Each representative supplied by that statement has multiplier one and therefore comes from a unitary point. Equality of cosets is preserved and reflected because the unitary level is the comap of the chart level.

For a coset of unitary valuation \(\lambda\), left multiplication by the inverse of \(\lambda(p)\) moves it to the zero slice. Its unitriangular representative then gives a representative of the original coset with the prescribed diagonal powers. In the converse direction, the valuation is additive along left multiplication by the diagonal point, and the upper unitriangular point has valuation zero. The chart diagonal valuation formula recovers the exponents of the diagonal powers.
