# Ordinary characters of finite orthogonal Hilbert sums

`HasGlobalCharacterSum` means that the ordinary character of a Hilbert representation agrees with the sum of the characters of a finite family on every global test function. The group and Haar measure are common to all terms.

`HilbertRepresentation.IsOrthogonalSumOf.hasGlobalCharacterSum` takes the closed ranges of the isometric inclusions in an orthogonal decomposition. Their supremum is the whole carrier by surjectivity of the finite sum. Trace invariance under the isometries onto these ranges and `hasTraceOn_sum_of_orthogonalFamily` then identify the trace of the whole representation with the sum of the traces.

`HilbertRepresentation.IsOrthogonalSumOf.of_hasGlobalCharacterSum` starts with a finite orthogonal decomposition of a unitary representation and another finite family of irreducible unitary representations. With global characters for the whole representation and both families, equality of the second character sum with the whole character gives a bijection of summands by `exists_equiv_of_finiteCharacterSum_eq`. Schur's lemma normalizes the matching intertwiners to linear isometric equivalences. Composing with the original inclusions gives the second orthogonal decomposition.
