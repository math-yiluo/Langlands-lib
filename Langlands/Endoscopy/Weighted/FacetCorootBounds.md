# Split bounds on brackets and separation by coroots

These lemmas in `Facet.Chart.CorootTest` are internal to the comparison
of the full fixer and the depth-zero radical lattice. They combine the
chart bracket relations with the valuation inequalities defining
`Chart.splitBound`.

Write $K=F^{\mathrm{sep}}$ and index the summands of the chart over $K$
by `Option R`. The label `none` has character zero and represents the
entire toral space. The label `some a` represents the line through the
chosen vector $X_a$, with character $a$. For a label $i$, write $\pi_i$
for `part C i` and $\lambda_i$ for `wt i`. The expansion formula and the
inequalities defining the split bound give
\[
 X=\sum_i\pi_i X,\qquad X\in B_d\iff\forall i,\ \pi_i X\in B_d,
\]
where $B_d$ denotes the split bound at $v$ and depth $d$.
`part_lie_toral` identifies $\pi_i[H,X]$ with
$\lambda_i(H)\pi_i X$. Here $H$ is a toral tangent and the notation
$\lambda_i(H)$ means evaluation of the tangent at that character.
The proof transports the pinned toral bracket through base change and
the adjoint action in the chart.

## Unit differences

`separate` finds a coroot tangent $H_c$ such that
$\lambda_i(H_c)-\lambda_j(H_c)$ has valuation zero whenever $i\ne j$.
The cases involving zero or opposite roots use $\pm2$ or $\pm4$.
For distinct nonopposite roots $a,b$, reducedness gives independence,
so the rank is at least two and the residue prime is at least five by
the goodness and rank hypotheses. The Coxeter weight
$\langle a,b^\vee\rangle\langle b,a^\vee\rangle$ belongs to
$\{0,1,2,3\}$ by the finite crystallographic bound and independence.
If the evaluations agreed modulo the residue prime on both $H_a$ and
$H_b$, that prime would divide four minus the Coxeter weight, an integer
between one and four. `FixesRational.addValuation_natCast` transfers the
result to the valuation on $K$.

## Bracket estimates

`root_pair` places $[X_a,X_b]$ in $B_{v(a)+v(b)}$, supported on the
character $a+b$. For opposite roots the bracket is an integer multiple of
an integral coroot tangent. When $a+b$ is a root it is an integer multiple
of $X_{a+b}$. The common normalization by words gives both statements via
`splitModelGood_of_pieces` and the normalized bracket relations in
`FacetSplitChartRelations`. In every other case the weight space argument
in `root_bracket_zero` gives zero.

In `bound_lie_component`, $X$ has zero toral component. To put
$\pi_m[X,Y]$ in $B_{d+e}$ one need only check $\pi_a X\in B_d$ and
$\pi_b Y\in B_e$ for nonzero input components whose characters sum to
$\lambda_m$. Expanding both vectors reduces this to `root_pair` and the
toral bracket. The bound for a scalar multiple of $X_a$ uses the shift
$d-v(a)$, so the two shifts add to the required output shift.
