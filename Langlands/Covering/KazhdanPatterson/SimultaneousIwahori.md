# Simultaneous Iwahori contractions

`Jacquet.HasSimultaneousIwahoriBasis N M O g` means that every neighborhood of the identity contains a compact open subgroup satisfying `IsIwahoriContraction` for all the elements `g i` with the same radical, Levi and opposite radical. The subgroup is common to the family. The contraction exponents may depend on the element.

The `comap` lemma generalizes `iwahoriContractionClosedEmbedding`. Pull back a common subgroup small enough to lie in the domain of a source factorization. Uniqueness of the ordered factors in the ambient group puts all three factors in the pullback. Conjugation and exhaustion descend through the homomorphism, and the embedding gives arbitrarily small pullbacks for the opposite contraction.

`hasSimultaneousIwahoriBasis_of_conj_diagonal` generalizes `exists_iwahoriContraction_of_conj_diagonal` to any family with a common Levi diagonalizer over a closed extension of local fields. Assume each diagonal has constant multiplicative valuation within each block and strictly increasing valuations across blocks. Every positive principal level over the extension works for every diagonal by `diagonalUnits_isIwahoriContraction`. Apply `comap` to the field embedding followed by the common change of basis, using the principal level one factorization over the original field.
