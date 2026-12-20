# Realizing the Levi coefficients

`WeakGlobalization.weakLeviTests` proves `WeakLeviTestsStatement`. The
proof implements the finite character calculation underlying isolation
after Arthur (6.4.2) and Mok (7.4.17), with the hypotheses recorded in
`WeakLeviTests`.

Suppose two component coordinates give the same character on the dual.
If their difference in `M.S` is nonzero,
`Module.Projective.exists_dual_eq_one` gives a linear form taking value
one on that difference. Evaluating the two characters on this form gives
opposite signs. They cannot agree, whether the second evaluation of the
form is zero or nonzero. Thus the coordinates coincide and the embedding
is injective on the original components.

Given a dual label, apply `Signs.Covers` to its additive representative.
For the resulting tuple of members take the product of their scalars.
It is nonzero by `Finset.prod_ne_zero_iff`. Split the product of the
coefficients into this scalar and the product of the coordinate
evaluations. By `map_prod` the latter is the coordinate evaluated at
the sum of the pulled-back labels, which is the prescribed label.
This gives the witnesses required by `LeviTests.Covers`.

Finally choose the archimedean test supplied for a tuple of local tests.
Applying the local expansion in each factor identifies its value with
`LeviTests.value` by `Finset.prod_congr`. Apply `RestrictedComparison.Factors`
to this very test and substitute the value in both resulting equalities.
The global witness was chosen before specifying a component, as required
by `LeviFactors`.
