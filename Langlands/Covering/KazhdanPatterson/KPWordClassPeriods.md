# Rational classes in the two labelled word traces

For an index type $D$, `KPClassCutoff` records a finite set $S$ of indices,
terms $J_i(x)$ for real cutoffs $i$ and a complementary contribution $R_i$.
Its `value` is
$$
  \sum_{x\in S}J_i(x)-R_i.
$$
The two constructions below take $D$ to be the rational conjugacy classes
of $\mathrm{GL}_{r+1}$. Both use compact measurable windows $B_i$ on the
ordinary determinant-norm-one quotient, with omitted volume tending to zero
as $i\to+\infty$. The class sets depend on the tests and word and are fixed
throughout this limit. The period cells in each complementary integral live
on the quotient appropriate to that operator.

## Ordinary trace

Take the split average $F$ of `kpLinearWordKernel`. The continuous map from
the norm-one group into the adelic group sends its rational embedding to
the usual rational embedding. Thus `finite_rationalClassSupport` applies to
$F$. In `kpLinearWordClassPeriods` each term is the integral of the rational
class kernel of $F$ on $B_i$ multiplied by the product of `periodHaarFactor`
and `kpLinearNormalization`. The complement uses the same factor on the
integral of the cell diagonal from `kpLinearRestrictedWordTrace.period_limit`.

Assume compactness of the additive adelic quotient and finiteness of the
ordinary period measure. The theorem `kpLinearRestrictedWordTrace.class_limit`
applies `integral_eq_sum_rationalClassKernel` and cancels the conversion
in the limit by `periodHaarFactor_mul_splitScale`. It obtains convergence of
`value` to the labelled ordinary word trace.

## Covering trace

For the covering word assume positive $r$, Mezo's first assumption, a
nonempty selected set and anti-genuine selected tests. Let $w$ be the
`coverSplitScale` divided by the product of `selectedCoverMass` and
`traceProductScale`. The covering kernel is the split average of
`selectedWordKernel` given by `coverSplitKernel`. The data
`KPTraceCoverData.coverWordClassPeriods` use $w^{-1}$ times the covering
class periods on $B_i$ and $w^{-1}$ times the complementary integral from
`traceTest_period_limit` on the inverse image of $B_i$.

Assume a nonzero finite invariant automorphic measure, central labels and a
finite volume period model with Haar measure projecting to the ordinary
norm-one Haar measure. Properness and measure preservation of the projection
give compact measurable windows upstairs with the same omitted volumes.
`KPTraceCoverData.traceTest_class_limit` rewrites the geometric integral by
`coveringPeriod_eq_preimage` and `coveringPeriod_eq_sum`, then cancels the
nonzero $w$ to obtain the labelled covering word trace.

These are separate limit formulas. They require no convergence of the
individual class periods or of the complementary integrals.
