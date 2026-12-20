# From local jet bounds to the codimension of a defect stratum

`sectionIncidence` proves [`SectionIncidenceStatement`](SectionIncidence.md)
using [`localBound`](LocalBoundProof.md),
[`positiveSupport`](../../AlgebraicGeometry/PositiveSupportProof.md) and
[`linearFlatJetEvaluation`](../Hitchin/LinearFlatJetEvaluation.md).
It formalizes the incidence argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 5.7.2,
pp. 103–104, for the stated family of sections. The local charts and the
sum formula for the geometric defect are hypotheses on the family.

The proof first fixes a common jet length
$L=2(d+\operatorname{rank}_{\mathbb Z} M)+1$ using `uniformLevel`.
Flat jet evaluation with at most $d$ marks and length at most $L$ gives
an integer threshold $d_0$. Taking $N=\max(0,d_0)$ gives
$d_0\le N<\deg D$. This choice is uniform over the representing scheme,
its open subscheme and the local charts.

The lemma `delta_eq_total` uses `deltaGeometricPoint` to test membership
in the stratum on a geometric lift. On that lift any two finite sets
consisting of exactly the points of positive weight coincide. The sum
hypothesis thus identifies the stratum with `totalWeightLocus W d`.
The positive support theorem gives its cover by ordered partitions and
reduces the codimension bound to a flat evaluation with one estimate per
mark. At $d=0$ the empty partition accounts for the empty support and
there is no nonempty tuple to test.

Consider a tuple of $n\le d$ distinct marks over an algebraically closed
field $K$, with parameter over an algebraically closed extension $\Omega$.
Use `smoothCurveFormalDisc` at each prescribed centre. For these discs,
`HasLocalDefectCharts` gives generators and trivializations over $K$
witnessing the positive defects of this section over $\Omega$. The
uniform evaluation theorem applies to these particular trivializations
at length $L$. By `openBlockEvaluation` the restriction to the open
remains flat, and the projected point of each block is the kernel of
evaluation at the corresponding truncated arc.

The isomorphism renaming the variables from `Fin r` to `ULift (Fin r)`
for $r=\operatorname{rank}_{\mathbb Z} M$ preserves this coheight by
`coheight_up`. The morphism $\operatorname{Spec} K\to\operatorname{Spec} k$
induces a field map, so `GoodCharacteristic` carries over to $K$. The
local bound now gives coheight at least $w_i+1$ for each weight
$0<w_i\le d$. For a partition of $d$ these bounds sum to $d+n$. The
positive support theorem accounts for the $n$ moving points on the curve
and gives the required codimension at least $d$ on the open.

The published source is `ngo-2010-fundamental-lemma-published`,
*Publ. Math. IHÉS* **111** (2010), PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
