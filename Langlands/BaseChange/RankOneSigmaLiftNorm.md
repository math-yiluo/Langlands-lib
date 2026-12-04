# Norm pullback for rank-one Shintani lifts

The theorem `IsShintaniLift.rankOne_normPullback` takes a rank-one Shintani lift whose two
representations have character models. It shows that the upstairs character is the
downstairs character composed with the field norm.

The rank-one norm association comes from
`IsCyclicAlgebra.isNormAssociated_rankOne` in the algebraic module
`Langlands.BaseChange.CyclicFieldNormProduct`. That module also proves the
field norm formula `IsCyclicAlgebra.norm_eq_prod_powers`. This module imports it,
so files that import this module still have both declarations.

For two character models of rank one, the Lean proof computes their
ordinary and twisted character values using the finite-dimensional
trace. The Shintani identity at the identity element gives the trace
of the intertwiner. Its value is the nonzero Shintani constant. For
any unit, the identity at its associated rank-one pair now gives the
norm pullback formula after cancellation.

This is the rank-one form of the central-character comparison in
Henniart and Lemaire (2011), II.2.9, Remarque (3), printed p. 70
(PDF p. 78), literature ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
The lemma uses the Library's pointwise `IsShintaniLift` hypothesis.
