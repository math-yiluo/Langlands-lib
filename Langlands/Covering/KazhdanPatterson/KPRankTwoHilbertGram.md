# Hilbert realization of the Weyl Gram coefficients

`ChartL2` requires a nonnegative Levi chart weight and square-integrability
of the induced restrictions in the corresponding weighted model. `chartL2`
obtains this from `inducedRestrictionMemLp` for the standard parabolic
presentation under the stated compactness and representation hypotheses.

`weylVector` takes the finite expansion of one Weyl term at the purely
imaginary parameter of the relative line and forms the same linear
combination of the weighted $L^2$ classes of its inducing forms.
`weylGram_inner` identifies the coefficient `weylGram` with the coroot
covolume times the inner product of the two vectors, in reversed order
because Lean conjugates the first slot. It expands both sums and uses
`inner_eq_inducedInnerProduct` on each pair of restrictions.
`weylGram_bound` applies Cauchy–Schwarz and $2ab\le a^2+b^2$ to bound
twice the norm of a mixed coefficient by the sum of the norms of the
corresponding self pairings.

`weylIndex_unique` shows that any two enumerations of the Weyl terms by
their prescribed signs on the relative line agree. Evaluating the two
actions on the constant coordinate one distinguishes the signs.
