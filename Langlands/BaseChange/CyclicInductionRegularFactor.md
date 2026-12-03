# Regular cyclic induction transfer factor

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)* (1995), §§3.2–3.3, printed pp. 139–140, define the transfer
factor using the Weyl discriminants and a product of resultants of
Galois conjugate characteristic polynomials. These lemmas establish
nonvanishing, local constancy and conjugation invariance on the locus
where restriction of scalars is regular semisimple.

The [characteristic polynomial factorization](CyclicInductionCharpoly.md)
makes every pair of distinct indexed factors coprime on this locus.
Thus every resultant in the product is nonzero. Acting by the cyclic
generator rotates the order of the polynomials. Moving the first
polynomial of degree `m` past the other `d - 1` polynomials reverses
that many resultants and contributes the sign `(-1)^(m * (d - 1))`.
The eigenrelation of `e₀` cancels this sign. The fixed-field property
produces the base-field unit `regularInductionFactorUnit` with image
`e₀` times the resultant product.

The resultant is continuous in the coefficients by the Sylvester
matrix formula. The base-field algebra map is an embedding in the
module topology, so the resulting unit varies continuously. Norms
contain the powers of degree `[E:F]` of base units, which form a
neighborhood of one in characteristic zero. The character with
norm kernel is therefore locally constant. The absolute values of
the two nonzero discriminants are locally constant by the valuation
topology, with the upper discriminant evaluated using its field norm.
Together these facts give local constancy and nonvanishing of the
product. Characteristic polynomials and Weyl discriminants are
invariant under conjugation in the extension group, and restriction
of scalars respects products and inverses.
