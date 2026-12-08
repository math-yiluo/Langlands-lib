# The real test operator on an automorphic summand

`harrisSummandNormOneAction` restricts the canonical right action at
infinity to an invariant automorphic Hilbert summand.
`harrisSummandRealOperator` integrates this action on the norm-one group
against the restriction of a Harris test. The restricted scalar test is
continuous and compactly supported, and the continuous Hilbert action
preserves norms, so its weighted orbit is Bochner integrable.

`harrisSummandRealOperator_commutes_levelOperator` proves that this
integrated operator commutes with the finite level convolution on the
same summand. A bounded finite operator passes through the real integral,
and the real and finite right translations commute before integration.
This supplies the real factor for the spectral comparison in Kottwitz
(1992), proof of Lemma 4.2.
