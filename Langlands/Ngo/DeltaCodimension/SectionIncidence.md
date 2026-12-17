# Codimension for local defects of a family of sections

`SectionIncidenceStatement` formulates the incidence argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 5.7.2,
pp. 103–104, for a linear family of coefficient spaces. It is a derived
statement. The specialization to the Hitchin base requires the geometry
of the twisted invariant space, the local comparison of §3.8 and the sum
formula of §4.9.

Fix a smooth proper geometrically connected curve $X/k$, a reduced root
datum with a base satisfying `GoodCharacteristic k`, and a family $c$ of
coefficient spaces as in `IsLinearCoefficientFamily`. Thus for each line
bundle $D$ the coefficients correspond to a finite sum of fixed vector
bundles tensored with positive powers of $D$. For every $d\ge 0$ there
is a natural number $N$ such that for $\deg D>N$ the following holds.
Let $A$ represent the functor of sections of $c(D)$ and let $U\to A$ be
an open immersion with $U$ locally noetherian. Let $\Delta$ be a geometric
defect on $U$, invariant under extensions of algebraically closed fields.
It must be the sum of the local weights $W$ over their finite positive
support at every geometric point.

The hypothesis `HasLocalDefectCharts` relates those weights to actual
sections. Suppose a geometric parameter over $\Omega$ has positive
weight at a point $x$ of the curve. For each formal disc over an
algebraically closed field $K$ whose centre extends to $x$ via
$\varphi:K\to\Omega$, there must be generators of the split toral
invariants over $K$ and a coefficient chart over this disc such that
`HasSplitDefect` holds with that weight for the arc of the given section.
This means the generic discriminant is nonzero, and twice the weight plus
the cameral conductor equals the discriminant order for a geometric toral
lift. The chart uses `ULift` for the finite set of coordinates to put it
in the same universe as the scheme. The corresponding polynomial rings
are related by renaming variables.

Under these hypotheses, the locus where `deltaAtPoint` is $d$ equals
the finite union of `partitionLocus W p` over ordered partitions $p$ of
$d$, and its `schemeCodim` is at least $d$. The conclusion concerns all
scheme points. It makes no assertion of disjointness of the partition
loci.

The degree threshold comes from simultaneous flat jet evaluation at up
to $d$ distinct points with common length `uniformLevel` for the rank
and $d$. For any such tuple over a field of definition, choose discs and
use the charts for the positive local weights. The evaluation identity
on the full section scheme restricts to the open, and the scheme point
of each block is the kernel of evaluation at the corresponding truncated
arc. The local estimate adds one unit of codimension per positive weight.
`PositiveSupportStatement` accounts for the moving points. Geometric
lifts and the finite sum identify the total weight locus with the stated
defect stratum, including the case of empty support.
