# Common CM bases with completion at the auxiliary place

`Langlands.Global.henniartCyclicCommonBaseRealizationAuxiliary` proves
`HenniartCyclicCommonBaseRealizationAuxiliaryStatement.{uK}` for arbitrary
`uK`. The proof uses the common rational CM Galois model for the two local
fields and their normal closure bounds. The two base fields are the
preimages of the local fields in that model. Their distinguished places are
cut out by the dense local embeddings, and the Galois comparison gives full
decomposition at the upper place. These steps use the construction of
`henniartCyclicCommonBaseRealization` in
[`HenniartCyclicCommonBaseRealizationProof`](HenniartCyclicCommonBaseRealizationProof.md).

The theorem `CMRealization.pairedPlaceConfiguration_of_le_withAuxiliary`
returns the lower paired configuration and the restriction of `flipPos`
to the lower model defining the auxiliary embedding. The same central
automorphism restricts to the upper model. Composing with both restrictions
gives compatible dense embeddings and hence a commuting completion square.
Conjugating the distinguished place by these restrictions transports
uniqueness of the upper place. The upper completion is composed with the
canonical equivalence to the image of the given cyclic local step in the
chosen algebraic closure of the lower local field.

If that cyclic subfield is contained in the local inducing field, the two
embeddings of the given upper local field into the ambient finite extension
have the same image by normality. The description of the inducing model
as a preimage then gives an algebra embedding of the upper model into the
inducing number field.

The image of `sqrtPos` in the ambient local field belongs to `ℚ_[p]`, so
`sqrtPos` belongs to the lower model. Its square `posSq` is a positive
rational number. The lemma `posSq_not_isSquare` rules out a square root in
the splitting field of the model polynomial, hence also in `ℚ`.
`Harris.hasEvenRealDegree_of_sq_pos` embeds the resulting real quadratic
field in the maximal totally real subfield and gives even real degree by
the tower law.

The original source locations and the derived auxiliary-place formulation
are described in the [statement](HenniartCyclicCommonBaseRealizationAuxiliaryStatement.md).
