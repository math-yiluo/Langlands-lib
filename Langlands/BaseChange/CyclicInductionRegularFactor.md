# Regular cyclic induction transfer factor

Henniart–Herb, *Automorphic induction for GL(n) (over local nonarchimedean
fields)* (1995), §§3.2–3.3, printed pp. 139–140, define the transfer
factor using the Weyl discriminants and a product of resultants of
Galois conjugate characteristic polynomials, multiplied by a fixed
scalar `e₀`. As in their Lemma 3.2, the lemmas here take `e₀` to be a
nonzero element of `E` satisfying `σ(e₀) = (-1)^(m * (d - 1)) e₀`, for
a generator `σ` of the cyclic extension `E/F` of degree `d`. On the
locus where restriction of scalars is regular semisimple, these two
hypotheses give the nonvanishing of the transfer factor
(`inductionTransferFactor_ne_zero`). Together with characteristic zero
of `F` and a character `κ` whose kernel is the norm subgroup, they also
give its local constancy (`locallyConstant_inductionTransferFactor`).
Invariance under conjugation in the extension group
(`inductionTransferFactor_conj`) holds for every `e₀`. Without `e₀ ≠ 0`
the descended element can be zero: for `d = m = 1` and `e₀ = 0` the
eigenrelation holds and the product vanishes.

The [characteristic polynomial factorization](CyclicInductionCharpoly.md)
makes every pair of distinct indexed factors coprime on this locus.
Thus every resultant in the product is nonzero. Acting by the cyclic
generator rotates the order of the polynomials. Moving the first
polynomial of degree `m` past the other `d - 1` polynomials reverses
that many resultants and contributes the sign `(-1)^(m * (d - 1))`.
The eigenrelation of `e₀` cancels this sign, so `e₀` times the
resultant product is fixed by `σ` and lies in the image of `F`. Since
`e₀` and the resultant product are both nonzero, the element of `F`
is nonzero. This gives the base-field unit
`regularInductionFactorUnit` with image `e₀` times the resultant
product.

The resultant is continuous in the coefficients by the Sylvester
matrix formula. The base-field algebra map is an embedding in the
module topology, so the resulting unit varies continuously. Norms
contain the powers of degree `[E:F]` of base units, which form a
neighborhood of one in characteristic zero. The character with
norm kernel is therefore locally constant. The absolute values of
the two nonzero discriminants are locally constant by the valuation
topology, with the upper discriminant evaluated using its field norm.
Under the hypotheses on `e₀`, these facts give the nonvanishing of
the product of the two factors, and, when `F` has characteristic zero
and the kernel of `κ` is the norm subgroup, its local constancy.
Characteristic polynomials and Weyl discriminants are invariant under
conjugation in the extension group, and restriction of scalars
respects products and inverses.

The rotation identity follows from `cyclicResultantProduct_map_generator`. [Resultants under the generator](CyclicInductionResultant.md)

Nonvanishing at a regular restricted matrix is `cyclicResultantProduct_ne_zero_of_regular_restriction`. [Restriction-of-scalars spectrum](CyclicInductionSpectrum.md)
