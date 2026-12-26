# From inverted weights to maximal grades

The normalizer in AGIKMS v3, §§1.7–1.8, is compared with maximal-step factors in §§2.1–2.3. `PairAssembly.decomposes_weightLine` derives the local-factor identities for this comparison from a decomposition of the actual Weil–Deligne pairs and the exponents of their twists.

`Grade` requires an equivalence from the constituent to the direct sum of the specified weight spaces, including monodromy. Every summand has the same shift on the parameter line. A list may be empty, in which case the constituent has to be equivalent to an empty sum. `Groups` uses one such list for the induced tensor in an exchange. For a sign change it concatenates the induced tensor list with the second grade, whose shift is doubled.

`Grade.euler` replaces the geometric Frobenius by the common choice using the inertia coset and applies invariance under equivalence and the Euler product for a direct sum. `Grade.epsilon` changes Frobenius in the full epsilon value. The underlying class splits additively, so twisting followed by the epsilon system gives the product of Deligne values. The quotient determinant splits by `quotientValue_directSum`. Both arguments use the list positions and hence preserve multiplicities.

`Groups.factors` computes the two factors of a maximal step for every twist and factor variable. A permutation from the inverted dual weights to the concatenated lists then gives all three evaluations required by `ArthurLine.Decomposes`. The reduced-label field permutation is a separate hypothesis, as are the graded equivalences, the exponent identities and the weight partition into steps. No nonvanishing assumption at the central parameter is used.
