# Computing coefficients for both classical groups

`Langlands.Endoscopy.Tempered.classicalIncidentChoice` proves
`ClassicalIncidentChoiceStatement`. The proof specializes the criterion
of `incidentChoice` to the rows of `classicalSeparableSlices`.

Keep the invariant map, commutators and centralizer coordinates supplied
by `classicalSeparableSlices`. For the given exponential chart, pairing
and separable row take its nonzero determinants $D_j$ on the quotients
by the commutator kernels and its positive mass coefficients $a_j$.
Put $u_j=|D_j|_F^{1/2}a_j$ with the residue-normalized absolute value.

Fix the germ, regular nilpotent terms and contraction parameter $s$.
Call $j$ incident at $r$ if
$$
x_r\in\overline{\{(s^2)^k\cdot(g^{-1}\cdot X_j)
             \mid k\in\mathbb N,\ g\in G\}}.
$$
Conjugating $x_r$ to $s^{-2}x_r$ gives $g$ with $s^2(g\cdot x_r)=x_r$.
Under the hypotheses on the invariant fiber, lattice and frame masses,
`classicalSeparableSlices` gives regular slices whenever the weights
satisfy $w_j=(\Delta_r|D_j|_F^{1/2})a_j$ on incident pairs. Associativity
identifies this with $w_j=\Delta_r u_j$. These are the fixed point and
slice criterion needed by `incidentChoice`.

It follows that each $r$ has a unique incident index $R(r)$ with
$u_{R(r)}\ne 0$. This single function $R$ works for every weight vector
$w$. The regular coefficients are $w_{R(r)}/u_{R(r)}$, so the coefficient
at $r$ is one if $w_j=u_j$ at an incident $j$.

For weights $u_jt_j$ use the same slice criterion with coefficients
$t_{R(r)}$. At each incident pair substitute $j=R(r)$ and commute the
two factors. For the even special orthogonal and quasi-split unitary
models the continuity and scalar commutation hypotheses follow from
`evenAction` and `unitaryAction`. The square conjugacies follow from
`evenOrbit` and `unitaryOrbit` applied to the given nilpotents.
