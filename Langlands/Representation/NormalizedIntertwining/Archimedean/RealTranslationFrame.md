# Transport to real paired coordinates

`TranslationSplit.RealTranslationFrameStatement` transports the exterior tensor inclusion used in the argument for Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7 (12), p. 630, to the coordinate realizations of the real group actions. Each `TranslationFrame` chooses its own involution for the paired basis.

`TranslationFrame.chart` applies the inverse basis matrix in the exterior tensor representation and then takes coordinates. Multiplication in the representation cancels the conjugating matrix in the real group action. `TranslationFrame.action_scalar` verifies triviality on scalar matrices by multiplying the powers from the exterior and dual indices, which have equal cardinality.

`TranslationSplit.frameInclusion` takes the inverse charts on both input factors and the ambient chart on the output of `tensorInclusion`. The maps are injective. For real matrices whose complexifications satisfy `Restricts`, `realTranslationFrame` proves equivariance by transporting the matrix identity through the three charts, first on pure tensors and then by addition.
