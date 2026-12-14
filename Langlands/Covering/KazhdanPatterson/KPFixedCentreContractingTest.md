# Power traces for contracting double cosets

This local calculation supplies an exponential expansion along one ray for the regular comparison method of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§15 and 19–20. It applies to a totally disconnected locally compact group with an Iwahori contraction and a complex admissible smooth representation. It does not require the group to be linear.

For a compact open subgroup $K$ and $g$ in the group, `kpContractingTest` takes the indicator of $Kg^kK$ divided by the product of the mass of $K$ and the index of $K\cap g^kKg^{-k}$ in $K$. With an Iwahori contraction, `distribution_kpContractingTest` identifies its character value with the trace of the $k$th power of the compression of $g$ to $K$-fixed vectors. The proof uses the double coset formula with identity twist and the multiplication rule for compression.

For a contracting element central in the Levi, `distribution_kpContractingTest_jacquet` evaluates this trace for positive $k$ on the $K\cap M$-fixed space in the unnormalized Jacquet module. The quotient map intertwines the compression with the Levi action and hence intertwines every power. Apply `trace_compressedAction_mul_of_iwahoriContraction` with the remaining $k-1$ factors in the commuting endomorphism. The zero power does not have this interpretation in general.

`exists_kpContractingTest_roots` writes all positive traces as power sums of a single multiset of nonzero complex numbers. The restricted Levi action is injective, so zero is absent from its characteristic roots. The trace formula follows by taking a matrix in a finite basis. The multiset size is the dimension of the fixed Jacquet space, bounded by the dimension of the original fixed space by surjectivity of the quotient map on fixed vectors.

These calculations assume contraction. They do not assert matching of orbital integrals or specify the support of the tests relative to the singular set of any particular cover.
