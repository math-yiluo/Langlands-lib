# Slicing the projected hull parallel to an added segment

`ChamberWeight.segmentVolume` proves both parts of
[`SegmentVolumeStatement`](SegmentVolume.md). Write $P_V$ for orthogonal
projection and $H_V(Y)$ for `projectedWeight V Y`, the Euclidean volume in
$V$ of the convex hull of the projected list. The argument uses the product
measure formula and the Gram determinant identity for orthogonal projection.

## One segment

Let $p=P_Vx$ and $W=V\cap x^\perp$. For any linear map $q$, the range of
`ends Y x t` after applying $q$ is the sum of the range of $qY$ and
$\{0,tqx\}$. Convex hull commutes with this sum, so `ends_hull` gives the
old hull plus the segment $[0,tqx]$. For $q=P_V$ and $p=0$ this leaves the
hull unchanged, which also handles $V=0$.

Suppose $p\ne 0$. For every $y$, `residual` proves

$$
 P_W y=P_V y-P_{\mathbb R p}(P_V y).
$$

The right side lies in $V$ and is orthogonal to $p$, hence to $x$. Its
difference from $y$ is a sum of a vector in $V^\perp$ and a multiple of
$p$, both orthogonal to $W$. Thus $(z,r)\mapsto z+r p/\|p\|$ maps
$W\times\mathbb R$ onto $V$. Pythagoras makes this an isometry for the
Euclidean product norm. In `split_coords` the inverse supplies coordinates
on $V$. Linear isometries preserve Euclidean volume, and
`WithLp.volume_preserving_ofLp` gives ordinary product measure in these
coordinates. The first coordinate of $P_Vy$ is $P_Wy$ and the coordinates
of $p$ are $(0,\|p\|)$.

Let $K$ be the old hull in these coordinates and put $d=t\|p\|\ge 0$.
For $z\in W$, adding the vertical segment replaces the fiber $K_z$ by
$K_z+[0,d]$. A nonempty fiber is compact and convex, hence is an interval
$[a,b]$ with $a\le b$. Its new interval is $[a,b+d]$, so even a singleton
gains length $d$. An empty fiber stays empty. Thus `fiber_gain` gives
the increment $d\,\mathbf 1_{\operatorname{pr}_1 K}(z)$. In `vertical_gain`,
`Measure.prod_apply` integrates this identity. Compactness gives measurable
sets and finite volumes for the passage to real numbers. Since the first
projection commutes with convex hull, `oneSegment` concludes

$$
 H_V(\operatorname{ends}(Y,x,t))=H_V(Y)+t\|p\| H_W(Y).
$$

## The finite expansion

For $a\notin A$, choosing a subset of endpoints for $A\cup\{a\}$ gives
exactly the same range as choosing endpoints for $A$ and then one of the
two endpoints at $a$ (`corners_insert`). Erasing or inserting $a$ realizes
both choices even though `corners` allows indices outside $A$.

For $s\subseteq A$, let $G_V(s)$ be the Gram volume of $(P_V x_j)_{j\in s}$.
Set $p=P_V x_a$ and $W=V\cap x_a^\perp$. Reindexing puts the new column
first. If $p=0$ the family is dependent and its Gram volume vanishes.
Otherwise $p$ is a basis of its line with Gram volume $\|p\|$.
`GMFamily.gramVolume_sumElim_sub_starProjection` removes the components
of the other columns along that line. By `residual` the remaining columns
are $P_W x_j$, so `gram_insert` gives in both cases

$$
 G_V(s\cup\{a\})=\|p\|G_W(s).
$$

The span for the enlarged subset is the sum of the old span and
$\mathbb R x_a$. Its orthogonal complement in $V$ is the orthogonal
complement of the old span in $W$. Including the product of parameters,
`piece_insert` therefore multiplies the summand in $W$ by $t_a\|p\|$.

`segments` inducts on $A$ with $V$ arbitrary. The empty subset contributes
$H_V(Y)$ because its Gram determinant and parameter product are both one.
In the insertion step, `oneSegment` yields a term in $V$ and a scaled term
in $W$. Applying the induction hypothesis to both gives the two sums over
subsets omitting and containing $a$, respectively. Only the parameters on
$A$ need to be nonnegative in the resulting formula. The proof allows an
empty initial list and dependent directions.
