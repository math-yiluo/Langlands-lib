# Pulling back tests on fixed grades

`Langlands.Endoscopy.Weighted.Facet.pullback` proves
[`PullbackStatement`](FacetPullback.md). Write $L(v,d)$ for the coordinate
lattice and $\rho_{v,d}$ for its reduction. The hypotheses place all finite
coordinate valuations on the same grid and put the images of the two
reductions in the indicated fixed grades. Neither reduction needs to be
surjective.

## Closure

Suppose $(w,s)$ lies in the closed cell of $(v,d)$. For a single
coefficient $z$, let $a$ be its cut at $(v,d)$ and $b$ its cut at $(w,s)$.
By `CutClosure.val_iff`,
$$
 a\leq \operatorname{val}(z)
 \quad\Longleftrightarrow\quad
 b\leq \operatorname{val}(z)\ \land
 (b<a\ \Longrightarrow\ b<\operatorname{val}(z)).
$$
This includes $\operatorname{val}(z)=\infty$. Once the bound at $b$ holds,
`bound_iff_vanishing` uses `GradedField.ker_reduce` to replace the strict
inequality by vanishing of the reduction at $b$.

For $z$ satisfying the bound at $a$, `project_coordinate` computes the
reduction at $a$. If $b=a$, the two reductions agree by substitution.
If $b\ne a$, `CutClosure.strict_of_ne` makes the bound at $a$ strict,
so the reduction there is zero. Indeed, equality would put $a$ on the
grid, and closure preserves every grid wall through the starting cut.

`Chart.Coordinates.Gridded.closureAt` applies these calculations to the
cut indexed by `none` for every character evaluation and to `some` of
each root for its coefficient. The weak bounds give
$L(v,d)\subseteq L(w,s)$ by `mem_lattice`. Inside $L(w,s)$ the vanishing
conditions at the decreased cuts say exactly that $\rho_{w,s}$ belongs to
`Transport.allowed`. For the toral component, vanishing on every character
is equivalent to vanishing of the linear map. On $L(v,d)$ the coordinate
calculation gives
$$
 \operatorname{project}(\rho_{w,s}(Y))=\rho_{v,d}(Y).
$$
Equality of the underlying toral and root components suffices for equality
in the fixed grade.

## Positive cocharacter step

Now start at $(w,s)$ and move to $(v,d)=(w+\delta\mu,s+2\delta)$ with
$\delta>0$. The given closure incidence still has $(w,s)$ in the closed
cell of $(v,d)$, so the moved lattice is the smaller one. For $X$ of
weight two, `Transport.step_fibre` identifies $X$ plus the higher weights
with the allowed vectors having the same projection as $X$. Indeed, the
root cut changes by $\delta(2-\mu(\alpha))$. The toral component and the
components below weight two must vanish, and exactly the weight-two
components survive projection.

Apply this equivalence to $\rho_{w,s}(Y)$ for $Y\in L(w,s)$. The allowed
condition gives precisely $Y\in L(v,d)$. There the projection formula
turns equality of projections into
$\rho_{v,d}(Y)=\operatorname{project}(X)$, in both directions. This is
`MoveAt`. The allowed set and the projection used in both comparisons
depend only on the common transport and the two positions with their depths.
