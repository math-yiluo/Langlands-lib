# Products over spectral factors and pairs of roots

These identities in `BlockStar` relate the spectral fields in
`kpStarSignFactor` to the product of root sums in `kpRootSumDiscriminant`.
They allow the two-field symbol formula of `KPStarTensorSymbol` to be
multiplied over all pairs of irreducible factors.

## Products on multisets

`pairs` multiplies a symmetric function with values in a commutative
monoid over unordered pairs of distinct occurrences in a multiset.
Inserting an occurrence multiplies the old value by its product against
each old occurrence. Symmetry makes this recursion independent of the
order of insertion. `pairs_add` separates the pairs in a sum of multisets
into the pairs within each summand and the pairs between them. For a
family indexed by `Fin r`, `pairs_fin` computes the product over
`KPIndexPair r` by inserting indices and assigning each pair to the
ordering \(i<j\). Equal values at different indices retain their
multiplicities.

## Norms and roots

For a monic polynomial \(Q\), `shift Q a` is multiplicative in \(Q\)
and equals \(\prod_b(a+b)\) in an algebraically closed extension, with
\(b\) running over the roots of \(Q\). This follows by evaluating the
factorization at \(-a\) and cancelling the two signs of degree \(\deg Q\).

In characteristic zero, for irreducible \(p\) with tautological root
\(a\) in `AdjoinRoot p`, `rootNorm p` and `sumNorm p Q` are the norms
of \(a\) and `shift Q a`. Both definitions default to one outside the
irreducible case. The embedding calculation adapted from
`KPStarSignScalarLawProof` identifies the norm with a product over roots
of \(p\). Separability makes the correspondence with embeddings count
each such root once. Thus `map_sumNorm` gives the product of \(a+b\)
over the roots of \(p\) and \(Q\) after extending scalars.

`detRoots P` multiplies the root norms over `normalizedFactors P`.
`cross P Q` multiplies the sum norms over the two multisets of normalized
factors. For monic \(P,Q\), their root multisets are the unions with
multiplicity of those of their factors. Consequently `map_detRoots`
gives the product of all roots of \(P\), and `map_cross` gives the
product of all sums of a root of \(P\) with a root of \(Q\).
