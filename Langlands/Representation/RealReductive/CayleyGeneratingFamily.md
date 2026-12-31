# One coroot family on the component pair

`P.HasGeneratingCorootFamily σ d` asks for an irreducible discrete series
constituent of the component coefficient and a full coroot family of length
$d$ on the identity component supporting that constituent. In the notation
of `CayleyConnectedFamily`, support includes the split part equality, the
parity tests and the series vector. In addition, the full group must realize
no single flip in the sense of `CayleySingleFlip`.

## A lower bound from one constituent

For a group of inner type, take an irreducible discrete series coefficient
and imaginary exponent. Suppose that on the component pair a single
constituent induces an orthogonal sum of $q$ fine component limits.
`exists_fineInductionSum_of_generatingLimits` produces a full fine induction
sum of length $m$ with $q\le m[G:G^\circ]$.

The proof uses `CayleyComponentGeneration` for the embedding and generation
property. `exists_componentInduction_sums` supplies a finite orthogonal
sum on restriction, possibly in a larger universe. `CayleyConjugateSum`
replaces its models by conjugates of the given limits and proves these are
fine with respect to the full group. Thus `CayleyComponentLimits` applies in
the coefficient universe. For the count, the original $q$ summands embed as
an orthogonal subfamily in the restriction. Apply `OrthogonalSubfamilyCount`
to the full sum and this subfamily.

At zero exponent, a generating family of length $d=n+1$ supplies $q=2^d$
by the common-parameter sum of `CayleyConnectedFamily`. The trace-dual vector
is the family vector. By `noRealizedSingularReflection_iff`, exclusion of single
flips excludes realizations of all singular reflections at this parameter.
This proves `exists_fineInductionSum_of_generatingCorootFamily`.

## Lifting through a coarser pair

`hasCayleyDecomposition_of_zeroLeviGeneratingCorootFamily` applies the
preceding argument on the zero Levi $M$ of a coarser pair on full real points.
It assumes the inner exponent vanishes and the inner coefficient has the
generating family. If the coarser Levi is proper, it also requires
$(D-1)[M:M^\circ]<2^d$ with natural subtraction, where $D$ is the dimension
of the original commutant. The count forces $D\le m$ in this case.

As in `CayleyComponentCoroots`, first choose a chamber for which the coarser
regular element lies in the closure. This retains the generating family
conditions and preserves the commutant dimension. The inner sum lifts by
`hasFineInductionSum_of_zeroLeviParabolic`, using either the full Levi case
or the dimension bound. Transfer back to the initial chamber and use the
fine sum criterion to obtain the per-datum Cayley decomposition.
