# Howe bounds with eventual covariance at each level

`conicHowe` proves [ConicHoweStatement](ConicGermReduction.md). Let $Y$ be a
finite-dimensional Lie algebra with central radical over a nonarchimedean
local field $F$ of characteristic zero. Write $N$ for `tripleCone Y` and
$d_n x=t^{2n}x$ for $t\in F^\times$ with $t^n\to0$. Assume `InnerLevels F R`
and `Tempered.ConicVanishing` for $t^2,N$ and the sequence $R_i$.

For any Schwartz–Bruhat test vanishing on $N$, its compact support misses $N$.
At a compact open period of the test, conic vanishing with exponent zero kills
all the coset tests in this support for sufficiently large $i$. This gives
pointwise concentration by
[`Tempered.ShellDescent.concentrates`](../Tempered/ShellDescentProof.md).

For the other bound, `ConicHowe.finite` proves that at **every** open
additive period the restrictions of the entire sequence span a
finite-dimensional space. The proof adapts [orbital Howe descent](OrbitalHoweProof.md)
to covariance on a tail of the sequence. The index at which the tail starts
can depend on the patch of directions and on the chosen level.

## Geometry of the directions

`mem_tripleCone_iff` identifies $N$ with the elements of $[Y,Y]$ whose
adjoint action is nilpotent. For a raising element $z$ of a triple $(h,z,f)$,
the relation $[h,z]=2z$ puts $z$ in the derived ideal and gives nilpotence
by `Sl2Weights.raise_nilpotent`. Conversely the derived ideal has
nondegenerate Killing form. As in [the rational triple argument](NullTripleProof.md),
`isNilpotent_ad_iff_derivedPart` passes nilpotence to this ideal and
`jacobsonMorozov` gives the required triple there for $z\ne0$. The center
projection vanishes precisely on the derived ideal. Its continuity and the
polynomial equations for nilpotence given by the adjoint characteristic
coefficients prove `isClosed_tripleCone`.

Use complexity zero off $N$ and $1+\dim Y-\operatorname{rank}(\operatorname{ad}z)$
on $N$. For each positive complexity, the nonzero directions of strictly
smaller complexity form an open set by closedness of $N$ and lower
semicontinuity of [adjoint rank](RankJumpProof.md).

## Small inner actions

Choose the coordinate sup norm in a basis, inducing the module topology.
Put $A(x)=\exp(-\operatorname{ad}x)$. On a neighborhood of zero the
operator exponential series converges, and evaluating it at any vector gives
the series in `InnerLevels`. Uniqueness of sums identifies the automorphisms
in the common family with these exponentials for both signs of $x$. For a
compact open level $M$, continuity at $(0,y)$ of $(x,y)\mapsto A(x)y$ and
compactness of $M$ give $A(x)M\subseteq M$ for all sufficiently small $x$.
The same inclusion for $-x$ gives equality since $A(-x)A(x)=1$.

As in [the transverse chart](../LieKernel/CartanSliceChartProof.md),
`WeylExpChart.hasStrictFDerivAt_exp_comp` and differentiation of evaluation
give the strict derivative of $(y,x)\mapsto A(x)y$ at $(z,0)$ as
$(u,v)\mapsto u+[z,v]$. `actions` uses this in two ways, following
[adjoint slice and shift](AdjointSliceProof.md).

* Restrict $y$ to $z+W$, where $W$ complements $[z,Y]$. The derivative
  remains surjective, so each point near $z$ can be moved into any prescribed
  neighborhood of $z$ in the slice by a small inverse action preserving $M$.
* For a tangent vector $[z,v]$, strict differentiability gives
  $A(av)s-s-a[z,v]=o(a)$ as $(s,a)\to(z,0)$. Thus the action sends $s$ to
  $s+a([z,v]+m)$ with $m\in M$, uniformly for $s$ in a neighborhood of $z$
  and sufficiently small $a$.

## A patch and its recurrence

At $z\in N\setminus\{0\}$ choose a triple, the [normal complement](NormalSliceProof.md)
$W$ with nonpositive weights, and a triple action $g$ for $t$ with multiplier
$c$. Then $gz=t^2z$ and $g^{-1}$ acts on the chosen basis of $W$ by
nonnegative powers of $t$. It preserves $[z,Y]$. Given a compact open period
$L$, [sliceLevels](SliceLevelsProof.md) supplies a refinement $M\subseteq L$
and a level $E$ such that $M\subseteq E\cap gE$ and $E/M$ is represented by
finitely many tangent vectors. Intersect their shift neighborhoods and take
a compact slice neighborhood $S$ of $z$ small enough that $d_1^{-1}gS$
consists of $z$ and nonzero directions of smaller complexity. This is possible
because $g$ preserves $W$ and any nearby distinct raising element on the
slice has larger adjoint rank.

Write $v_M(x)_i=R_i(1_{x+M})$. Take a compact neighborhood $U$ of $z$ on
which the slice can be reached. By `SliceAt.thicken` there is a compact set
$K$ of nonzero directions of smaller complexity such that small translates
of $d_1^{-1}gS$ lie in $U\cup K$. Use the common family threshold at $M$ and
the threshold for $g$ at $E\cap gE$. Their maximum $B$ works for both
comparisons below, independently of $x$ and the scale $n$.

Suppose $d_{n+1}x\in U$. A level symmetry carries $x$ to $y$ with
$d_{n+1}y\in S$. For large $n$, apply the tangent shifts with $a=t^{2(n+1)}$.
After undoing the normalization they carry $y$ to each translate for $E/M$
modulo $M$. Thus for $i\ge B$,

$$
 [E:M]v_M(x)_i=v_E(y)_i=c\,v_{gE}(gy)_i
      =c\sum_j v_M(gy+b_j)_i,
$$

where $b_j$ represent $gE/M$. The factor $c$ has this orientation because
pulling the test of $gy+gE$ back along $g$ gives the test of $y+E$.
The normalized centers $d_n(gy+b_j)=d_1^{-1}g(d_{n+1}y)+d_n b_j$ all lie
in $U\cup K$ for large $n$. Only finitely many shifts occur on either side.

## Finite spans

Use [CosetDescent.Good](CosetDescentProof.md) for the existence of a single
finite span containing all vectors whose centers normalize into a given set
at any scale. In `good_step`, start with the bound for $K$ and the bound
for the finitely many initial scales on $U$. Adjoin the image of
$\mathbb C^{\{0,\ldots,B-1\}}$ by extension by zero. This accounts for the
entire difference between the two sides of the recurrence as sequences.
Division by the positive index $[E:M]$ now gives the bound on $U$ by
induction on scale. Off the cone, a compact neighborhood disjoint from $N$
contains each whole normalized coset for centers sufficiently close to the
base point and all large scales, by the tube lemma. Conic vanishing gives
the same step with zero right side and $K=\varnothing$.

Induct on complexity. Compactness combines the local bounds on $K$ at level
$M$, and `good_coarser` recovers a neighborhood bound at $L$. A center
outside $L$ first enters $L$ in the compact shell $L\setminus d_1 L$, which
avoids zero. The bound there and the finite set of values on $L$ cover all
centers. `CosetDescent.howe` uses the spanning property of coset tests and
duality to obtain finite rank on tests with any open period. Choosing a
compact open subgroup from the exhaustion of $Y$ gives the common level
in `Tempered.LocalHoweBounds`.
