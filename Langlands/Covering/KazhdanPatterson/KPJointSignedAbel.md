# The signed split slope as a torus period

For a `SignedWordPair` let $F$ and $U$ be its two compact tests. The
quantity `abelPeriod` is the ordinary rational periodization of the Abel
transform of $F$ at the identity class of the diagonal torus. The measures
on the adèles and the compact factor enter the Abel transform.

Assume that the signed sum of the two local masses at the selected
infinite place is zero. The defining equalities of the pair identify
its Jordan tests with the ones in `KPJointJordanLinear` and
`KPJointJordanCover`. Thus `linear_jordanCancellation` holds at every
rational scalar. Under the radial model and unitarity assumptions,
`cover_jordanCancellation` holds whenever the scalar has a local $n$th
root at the selected place.

For the ordinary scalar term, integrability follows by viewing the test
as the Abel kernel at a scalar diagonal. Fubini gives integrable additive
slices for almost every compact parameter. The local cancellation makes
each such slice integrate to zero by `KPRankTwoJordanAdditiveZero`.
This proves `linear_jordan_zero` and removes the entire scalar correction
in `splitOrbitSum_eq_abel`.

Under split scalar matching at all infinite places, `splitSlope_abel`
therefore expresses the unscaled split slope as
$$\frac{c_0}{2n}\,2(n-1)c\,\mathrm{abelPeriod},$$
where $c_0$ is the split degree factor. The positive measure constant $c$
from the Abel change of variables works for all words and all choices of
their signed pairs.
