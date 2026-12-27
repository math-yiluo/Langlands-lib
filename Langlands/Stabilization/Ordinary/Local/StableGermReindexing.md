# The identity column in stable germ regrouping

`StableGermReindexingStatement` supplies `StableProperGermFibres` for a
finite family of strictly intermediate Levis $l$ in the stable recursion.
This is a criterion on the stable equisingular filter at $D$. The proper
terms $R_j$ are given in the target duals of the nonidentity ambient
parameters $j$.

`stableGermProjection` adjoins the identity to these ambient indices and
sends it to the identity at each $l$. In the projected parameter space
`none` represents all omitted nonelliptic projections, `some none` is the
identity, and `some (some r)` represents the elliptic parameter $r$ of the
lower stable recursion other than the identity. Only the last two kinds
contribute. The identity has index one. Other contributing parameters have
their matrix centre indices. Grouping the omitted projections into a single
value affects no contributing fibre.

`ReindexedStableGerms` requires projections for all $j$ and linear target
terms $h_{lr}$ for the lower recursions. The following conditions hold
simultaneously for sufficiently near $\delta$.

* There are terms $Y(j,l)$ expressing $R_j(\delta)$ as the extended stable
  integral on the ordinary diagonal projection plus the sum of $Y(j,l)$
  over elliptic projections.
* The stable germ $g_l$ is given at $\delta$ by `stableWeighted` applied to
  $k_l$ and $h_{lr}$, so it equals the lower invariant argument $k_l(\delta)$
  minus the weighted transfers of $h_{lr}(\delta)$.
* `stableGermArguments` takes the value $g_l(\delta)$ at the identity and
  the transfer of $h_{lr}(\delta)$ at $r$. For each such parameter the
  argument and its lifts satisfy `LiftedGermFibre` for the upper comparison
  inputs at system $Z$. The terms in `stableGermColumns` are the stable
  upper integral at $g_l(\delta)$ on the identity column and the transfers
  of $Y(j,l)$ on the other columns.

The conclusion gives the transferred decomposition, nonzero indices for
elliptic Levi parameters, geometric arguments with the upper integral
evaluations over their fibres, and lower sums equal to $k_l(\delta)$.
The bijections identifying lifts and the matching of individual terms
remain hypotheses.

The construction follows Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.2.4 (1) and II.2.5 (5)–(6), pp. 265–267 for
the regrouping. It isolates the proper terms for the stable expansion in
Arthur, *A stable trace formula III*, §3, (3.5)–(3.6), p. 35. Using the
upper comparison to replace an endoscopic integral by an invariant one is a
separate step.
