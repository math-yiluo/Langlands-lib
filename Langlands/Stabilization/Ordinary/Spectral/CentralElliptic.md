# Elliptic transfer at projected central heights

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.3.6, pp. 965–966, apply the elliptic
decomposition (1) to the test cut off at one height. We derive the
coefficient estimate allowing the central height projections of the
remark in VIII.2.2, p. 958. This is the tempered elliptic step in the
decay argument for Arthur, *A stable trace formula III*, §4, proof
of Lemma 4.3, pp. 56–57.

## The two transfer rows

Fix an ordinary orbital chart $O$ with heights in a subgroup
$\Lambda\subset V$ and a `TransferChart` $P$ for its compact
quotient. For each elliptic datum $d$, write $B_d$ for the stable
space at the top pair, $j$ for a regular index of the corresponding
row of $P$, and $h_j\in\Lambda$ for its height.

`CentralAuxiliary` supplies a second chart with central character,
a projection of its auxiliary heights to $V$, and a compact transfer
$u_d$ from central classes to the same $B_d$. The regular set of this
matching must contain the regular set of the ordinary row. Every index
in the support of the auxiliary row at $j$ must have projected height
$h_j$. The corresponding ordinary support condition is part of $P$.
The two systems use their own given transfer coefficients with the
measure factors included.

`ordinaryRow` evaluates the ordinary matching combination on an almost
compact class $x$. `CentralAuxiliary.value` evaluates the auxiliary
combination on an almost compact central class $a_d$. Suppose these
uncut values agree for each $d,j$. At height $y$, applying the
ordinary transfer to the slice $x_y$ multiplies the first combination
by $1_{\{y\}}(h_j)$, by `eval_transfer_component`. On the central side
`CentralAuxiliary.component` transfers the finite sum of components
over the projected height, denoted $a_{d,y}$. By
`eval_projectedComponent` every term of the matching combination
acquires the same indicator. The compact stable classes agree by
determination on the ordinary regular set (`transfer_central_component`).

## Coefficients and the correction

Take finitely many elliptic data. For forms $L_d$ on $B_d$ and their
summed pullback $T$ under $P$, `elliptic_central_component` yields
$$
  T(x_y)=\sum_d L_d(u_d(a_{d,y})).
$$
Suppose each $a_d$ belongs to `centralHeightClasses` for a family
$\psi_d$, as for example under `CentralTheta.mem_centralHeightClasses`.
Assume each $T$ in the specified family $\chi$ has such an elliptic
decomposition with $L_d\circ u_d\in\psi_d$. For finite-dimensional
$V$, `decreasing_component` applies the projected estimate to each
summand. `schwartz_of_central_auxiliary` adds them to prove
`IsSchwartzClass` for $x$ and $\chi$.

`schwartz_epsilon_of_central_auxiliary` takes $x=\theta^E f$ for
$f$ in `tests00`. It additionally assumes a Schwartz estimate for
$\theta f$ and `Epsilon.Realizes` with comparison map
$\theta-\theta^E$. It uses `schwartz_epsilon` to include the compact
remainder. The regular defect is endoscopic minus ordinary as in
VIII.4.4(1), p. 975. The comparison order follows Arthur's unnumbered
identity on p. 57. The display after VIII.4.4(5), p. 977, prints the
opposite theta difference, as discussed in `EpsilonHeights`. The
conclusion is the estimate of the kind in VIII.4.4(6), p. 978, for
the given family $\chi$.
