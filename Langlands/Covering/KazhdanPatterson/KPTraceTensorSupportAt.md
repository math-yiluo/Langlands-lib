# Finite place support of split averages of restricted tensors

`kpTraceTensorSupportAt` expresses two implications about nonzero values
at a fixed finite place. For the linear test the local factor must be
nonzero at the projected coordinate. For the covering test there must be a
lift of that coordinate on which the local covering factor is nonzero.
The assertion concerns nonzero sets and makes no choice of local section.

`kpTraceTensorFactors.supportAt` proves both implications for the tests of
`KPTraceAdelicTensor`. A nonzero normalized split average gives a point
with nonzero tensor value above the given argument. On the linear side,
surjectivity of the adelic covering projection allows us to compute the
finite coordinate using `kpSplitCentreQuotientProjection_eval_finite`.
The linear product has finite multiplicative support because the argument
is restricted and almost all factors are level indicators. On the covering
side we lift through the cover map, use `kpTraceCoverSplit_apply` and the
same finite evaluation formula, and apply the product identity and finite
multiplicative support from `IsGenuineLocalFactors`. In either case a zero
local value would force the entire product to vanish.

`kpTraceTensorSupportAt.elliptic` transfers local regular ellipticity on
these nonzero sets to `kpTraceEllipticAt` for both tests. This argument
applies before the full central averages of the two tests are taken.
