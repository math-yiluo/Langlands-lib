# A common covering operator for all spectral labels

`kpFullTestOperator` applies the outside-level projection, the integrated archimedean test, and the ordered product of finite tests on the whole quotient $L^2$. Its definition is independent of a discrete decomposition, a coefficient character and a spectral label. The given continuous orbit maps and the right invariance of the quotient measure give unitarity of the archimedean action.

For the inclusion $J$ of `kpLabelSpace` into the quotient space, right translation commutes with $J$. The projection and finite-product transport lemmas from `KPLabelRestrictedActionProof` apply to this intertwiner. For the archimedean factor, `kpIntegratedKernel_intertwine` gives the analogous identity by integration. Composing the three identities and precomposing with the orthogonal projection onto the label gives `kpLabelTestOperator.eq_full`.

For the finite and infinite homomorphisms in `KPTraceCoverData`, the resulting common operator is `fullTraceTest`. The equality `traceTest_eq_full` identifies `traceTest` with this operator precomposed by the orthogonal projection for the given label. This is an operator identity and requires no trace-class hypothesis on the common operator.
