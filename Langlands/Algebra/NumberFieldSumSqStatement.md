# Sums of squares in a number field

`Langlands.NumberFieldSumSqStatement` asserts that if an element $x$ of a number field $F$ has strictly positive image under every ring homomorphism $F\to\mathbb R$, then $x$ is a finite sum of squares in $F$. When there are no real embeddings the hypothesis is empty. The conclusion allows the empty sum, and gives no bound on the number of terms.

This is the number field case of the ordering criterion for sums of squares. Its derivation uses the extension of a preordering of a field to an ordering, together with the fact that every ordered field algebraic over the rationals is Archimedean. The ordered field then embeds into the reals by `Real.nonemptyOrderRingHom`. The formulation is useful for changing a polarization by a self-adjoint element whose sign has been determined at the real places.
