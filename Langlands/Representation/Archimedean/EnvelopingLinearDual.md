# The enveloping action on the algebraic dual

`linearDualLie` acts on a linear functional by precomposition with the
negative Lie operator. The evaluation pairing is Lie invariant, so
`ComplexLinkedLanglandsQuotientDuality.bilin_envelopingAction` gives
\((u f)(v)=f(u^{\mathrm t}v)\) for the principal transpose
\(X^{\mathrm t}=-X\).

`tr_mem_envelopingCenter` gives preservation of the center under the principal
transpose. If the transpose of \(u\) acts by a scalar on the original module,
`contragredient_scalar_of_tr_scalar` gives the same scalar action of \(u\) on its
algebraic dual.
