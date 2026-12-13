# Length bound for genuine principal series in rank two

`HasSimpleProperFactors` says that every nonzero proper invariant subspace
and the quotient by it are irreducible. It allows irreducible representations.
The following internal consequences of Borel Jacquet theory explain its use
for genuine principal series.

`rankTwo_jacquet_length` computes the length of the normalized Borel Jacquet
module. The simple factors in `kpPrincipalBorelJacquet` are indexed by the
permutations of two letters, so the length is two. This count works without a
regularity assumption on the inducing character.

`rankTwo_simple_proper_factors` applies the length bound for a family of
exact functors to the single normalized Borel Jacquet functor. To see that it
detects each irreducible subquotient, the proof first equips the subquotient
with the genuine action inherited from the principal series. By
`subsingleton_of_torusInduction_subquotient` vanishing of the Borel Jacquet
module would imply vanishing of the subquotient. Exactness then gives the
assertion for all nonzero proper invariant subspaces.

`HasSimpleProperFactors.socle_ker` is a general consequence for a reducible
smooth representation with an irreducible head in the sense of
`Classification.IsIrreducibleHead`. Every projection onto this head has a
nonzero proper kernel, hence a simple kernel. Any irreducible embedding has
nonzero proper image, so the quotient by its image is also simple. Uniqueness
of the kernel of irreducible quotients identifies this image with the kernel
of the original projection. This proves the strong socle property.
