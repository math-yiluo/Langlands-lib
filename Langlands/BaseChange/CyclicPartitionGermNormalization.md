# Column normalization of compact germ traces

`CyclicPartitionGermNormalizationStatement` concerns the induced Steinberg
products indexed by partitions in the compact germ expansion. The
determinant character has kernel given by the orders divisible by the cycle
length \(r\). The field measure gives the integer ring volume one, and the
group measure gives the standard maximal compact subgroup volume one.

Suppose the admissible partition representations carry determinant-twist
intertwiners whose rotation-coset traces satisfy the signed shape pairing at
one rotation parameter \(k\) coprime to the slope denominator \(e\). Then
each of their twisted distributions equals the distribution of an operator
induced from block intertwiners that fix the column-parahoric invariants.

`cyclicPartitionGermNormalization` chooses the block operators using
`cyclicSteinbergOrderSliceAtRank`. The induced partition representation is
irreducible by Bernstein's theorem on normalized induction of unitary
generic factors. Schur's lemma therefore gives a scalar relating the two
twisted distributions. Injectivity of `howeGermShapePairing` supplies a
rotation test with nonzero pairing for the function supported at the given
partition with value one. On this test the column-normalized induced
operator has the signed binary table count of
`cyclicPartitionRotationNormalization`, and
`card_binaryTables_eq_incidenceCount` identifies this count with the
prescribed pairing. Evaluating the scalar identity on that test gives scalar
one.

The normalization uses Waldspurger, *Intégrales orbitales tordues
sur \(\mathrm{GL}(N)\) et corps locaux proches*, V.11 and VII.2, for the
rotation pairing in the compact germ expansion.
