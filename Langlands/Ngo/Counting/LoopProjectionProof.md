# Computing the projection of a Laurent loop

`Langlands.Ngo.Counting.loopProjection` proves `LoopProjectionStatement`.
The proof tracks the maps of schemes through the two
pullbacks used for the integral orbit condition of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.2 and 8.2.

First `rationalLoopEquiv_left` computes the underlying map of the loop for
one model on the power series disc. The identification of the punctured
disc over the ground field has underlying identity. The remaining maps
are the inverse generic identification and the projection from the generic
fibre, by `baseChangeBasePointsEquiv_left`.

Projection along the change of disc then removes the inverse comparison of
iterated pullbacks by `Descent.pullbackComparison_inv_fst`. For the change
of integral coefficients, `IntegralModel.baseChangeGenericIso_hom_fst`
expresses the projection through the forward generic comparison. This
cancels its inverse and leaves the coefficient point followed by the
original inverse identification and projection. Finally
`baseChangeCoeffEquiv_rationalConjugate` computes conjugation on that
coefficient point. Associativity gives the claimed precomposition formula.
