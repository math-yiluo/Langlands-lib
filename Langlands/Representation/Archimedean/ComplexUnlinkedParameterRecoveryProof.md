# Recovery of an unlinked complex parameter from its two exponent lists

`Langlands.Archimedean.complexUnlinkedParameterRecovery` proves
`ComplexUnlinkedParameterRecoveryStatement`. It recovers a list of unlinked complex
characters up to permutation from the two lists of exponents, each given up to
permutation.

The proof uses strong induction on the length of the first list. If it is empty,
the equality of lengths of the lists of `z` exponents forces the second list to
be empty. Otherwise, take the coset of the integers represented by the head's
`z` exponent. The two exponents of each character belong to the same coset since
their difference is its integral weight. The proof filters the finite set of
characters to this coset and chooses the least `z` exponent and the greatest
conjugate exponent, comparing real parts.

`exists_pair_of_extremal_exponents` shows that an unlinked list with those
extrema contains a character with both of them. If a character attaining the
first extremum and a character attaining the second each missed the other,
subtracting the second character's exponents from the first would give two
strictly negative integers. The differences are integers by coset membership,
nonpositive by extremality, and nonzero by the assumed mismatch. Their product
would be positive, contradicting pairwise unlinkedness by the symmetry of
linkage. The permutation hypotheses transfer the extremal inequalities and
membership to the second list, so the same argument finds a character there
with the same pair of exponents. Subtracting the exponents gives the weight,
and their mean gives the parameter `exponent`. The character formula and
`ComplexCharacterDataLemmas.ext` then identify the two records.

`List.perm_cons_erase` moves one occurrence of the common character to the head
of each list. Mapping these permutations to each exponent list and canceling
the common head yields the two required permutations for the erased lists.
Unlinkedness passes to sublists by `List.Pairwise.sublist`. The induction
hypothesis applies to the shorter lists, even when either list has repeated
characters. Prepending the common character and composing the permutations
gives the result.

The linkedness condition comes from Tadić, *GL(n, ℂ)^ and GL(n, ℝ)^* (2009),
§3, p. 11 in the author's PDF (literature ID `tadic-2009-gl-n-c-gl-n-r-unitary-duals`,
SHA-256 `bbfcbe692cf241d7281ccb9a19ac6ab00db35744d83192ecf0e57f30f3a904c9`).
The recovery follows the combinatorial argument on the
[statement page](ComplexUnlinkedParameterRecoveryStatement.md).
