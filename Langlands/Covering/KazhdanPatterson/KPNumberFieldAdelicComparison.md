# The number field adele ring on the completions of the local symbols

Let \(K\) be a number field. `KPNumberFieldAdelicCover` builds its
restricted product over the places of `KTheory.NumberFieldPlace K`, on
the completions `KTheory.placeCompletion K v` that carry the local
Hilbert symbols. At a finite place this completion is the completion
for the absolute value of the place, with its valuation subring; at an
infinite place it is the archimedean completion, with no integrality
condition. This file compares that restricted product with the
standard adele ring `Langlands.Global.Adeles K` of
`Langlands.Global.Adelic`.

The instance `kpNumberFieldPlaceTopologicalSpace` gives every one of
these completions its completion topology, and
`KPNumberFieldRestrictedAdeles` is the restricted product with its
native restricted-product topology.

`kpNumberFieldAdeleEquiv` is a ring isomorphism
`KPNumberFieldRestrictedAdeles ≃+* Adeles K`. At a finite place it
applies the canonical isomorphism `finitePlaceCompletionRingEquiv`
from the absolute-value completion to the adic completion. That
isomorphism maps the valuation subring onto the adic integers, by
`finitePlaceCompletionRingEquiv_mem_integers_iff` together with the
description of both subrings by norm at most one. Hence the placewise
map preserves the cofinite integrality conditions in both directions.
At an infinite place both sides use the same completion and the map is
the identity.

`kpNumberFieldAdeleEquiv_diagonal` shows that the isomorphism takes
`kpNumberFieldAdeleDiagonal a` to the standard diagonal image
`Langlands.Global.diagonal K a` of each \(a\in K\). At a finite place
this is `finitePlaceCompletionRingEquiv_toCompletion`.

`kpNumberFieldAdeleHomeomorph` is the same map as a homeomorphism.
Continuity of the forward map follows from continuity of the infinite
evaluations and of the placewise finite map of restricted products,
since each local isomorphism is continuous. For the inverse, the
finite adeles carry the inductive-limit topology of the charts indexed
by cofinite sets \(S\) of finite places. The chart of \(S\) consists of
the finite adeles whose coordinates are integral at every place of
\(S\), with arbitrary coordinates at the finitely many finite places
outside \(S\). The inverse sends the product of this chart with the
infinite factors into the chart of the source that imposes the same
integrality condition at the finite places of \(S\) and none at the
infinite places. There it is continuous coordinate by coordinate,
because each inverse local isomorphism is continuous. The chart
inclusions are continuous, which gives continuity on the full product.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §0.2, pp. 49–51 (PDF pp. 16–18), for the restricted
product of the local groups and the rational diagonal.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
