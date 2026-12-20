# Proof of epsilon multiplicativity for weight spaces

`weightEpsilon` proves `WeightEpsilonStatement`. The proof uses the
binary-sum theorem `conditionalEpsilonValue_sum`, which incorporates the
monodromy quotient, and invariance under equivalence of pairs.

If the finite index type is empty, the given equivalence implies that
the carrier of $A$ has just one element. Indeed two vectors have the same
image by extensionality on the empty direct sum. The unique linear
isomorphism $A\to A\oplus A$ is then an equivalence of pairs, since
both the Weil and monodromy intertwining equations hold on a singleton.
Consequently the epsilon value equals its own square. It is a unit, so
it is one, the product over an empty family.

Otherwise choose a bijection from `Fin (n + 1)` to the index type.
Compose the given equivalence with `directSumReindexEquiv` to obtain a
direct sum in the same universe as the original pairs. Continuity of
this sum follows from continuity of the summands by
`directSum_isContinuous`. Transfer the epsilon value along this composite
and apply `prod_of_directSum` from `ArithmeticEpsilonDirectSum` with
the two properties above. Reindexing the product by the same bijection
gives the desired equality for the original family.
