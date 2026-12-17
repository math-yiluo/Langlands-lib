# The partition cover and its codimension

The argument for `Langlands.AlgebraicGeometry.PositiveSupportStatement`
uses the moving point estimate `movingPointIncidence` from
`MovingPointIncidenceProof`. This is
the partition step in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 5.7.2, pp. 103–104 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Here the local weights are arbitrary natural numbers. The hypothesis on
flat evaluation and the extra unit of codimension in each block takes
the place of the interpolation and local estimates in the application.

## Enumerating the support

`totalWeightLocus_eq_iUnion` keeps the same geometric lift in both
directions. For a finite positive support $s$ of total weight $d$,
`enumerateSupport` chooses a bijection from `Fin s.card` to $s$.
`List.ofFn` lists the weights in that order. Every entry is positive,
and reindexing the sum by the bijection gives $d$, so the list defines
a composition $c$ of $d$. The list length identifies `Fin c.length`
with the original index type. The resulting tuple is injective and
covers every point of positive weight.

Conversely, map the finite set of all indices along the given injective
tuple. Positivity of each part and the covering condition identify this
image with the whole positive support. Summing over the image counts
each index once, so `Composition.sum_blocksFun` gives total weight $d$.
This proves a finite cover since `Composition d` is finite. Different
orders can give overlapping pieces.

## Bounding coheight

For $d=0$ the claimed lower bound is automatic. For $d>0$ take a point
of a partition locus and a witnessing geometric lift. The tuple length
and each weight lie between $1$ and $d$ by the bounds for compositions.
Forgetting from the category over the base preserves injectivity of this
tuple, since equality of the underlying morphisms implies equality over
the base. The triangle for each morphism gives the required base point.

`positiveSupport` applies the moving point estimate to these morphisms
with their actual weights. The flat evaluation hypothesis then supplies
the block bounds for every descent of the tuple. Their extra unit per
point accounts for the moving points, giving a lower bound on coheight
by the sum of the weights, namely $d$. Taking the infimum over all
points gives the bound for this partition locus. Every point in the
union belongs to one such locus, so the same bound holds for the
infimum defining `schemeCodim` of the total weight locus.
