# Changing coordinates in a matching of stable factors

The comparison `CommonFactors` in `GeometricTrace` uses the actual successive quotients of two stable series. To use a comparison made in models of the representations, one must transport both series together with their operators. This module derives that change of coordinates from `RepFunctorFiltration.isoTransport` and its graded isomorphisms for constant functors.

Let an equivariant isomorphism $e:R'\to R$ satisfy $eT'=Te$. The series `StableSeries.pullback` has steps $e^{-1}(F_i)$, stable by the displayed equality. On each successive quotient `pullbackEquiv` acts in the direction of $e$. The proof of `pullbackEquiv_op` lifts a class to the upper step via the surjective graded projection. On representatives, compatibility of the two induced operators reduces to $eT'=Te$.

`CommonFactors.of_charts` keeps the matching of indices, composes each matched equivalence with the two quotient identifications and cancels the conjugations on operators. `CommonFactors.symm` inverts the index bijection and the equivalences. For each target index the proof writes it as the image of a source index before inverting the corresponding equivalence, which accounts for the dependent types of the pieces.

`CommonFactors.of_conjugate` specializes the chart argument to the case where the operators in the models are defined by conjugation. The intertwining conditions follow by cancellation of each equivalence with its inverse.
