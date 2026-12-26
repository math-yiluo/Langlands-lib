# Proof of finite descent through chamber sums

`Langlands.Stabilization.Local.Chamber.chamberDescent` proves the full
[`ChamberDescentStatement`](ChamberDescent.md). The contour argument comes
from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3, proof of (2), printed pp. 939–940 (PDF pp. 379–380), and
its repetition in VIII.1.4, proof of (2), printed pp. 942–943 (PDF
pp. 382–383): for $\tilde S'=\tilde S\cap\tilde L$ the point
$\nu_{\tilde S}$ is replaced by $\nu_{\tilde S'}$, since the segment between
them meets no polar hyperplane, and the weights $\omega_{\tilde S}(X)$ with
the same intersection add up to $\omega_{\tilde S'}(X)$ by 1.1(5). The source
is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

The analytic inputs are `shiftedCoefficient`, which proves
`ShiftedCoefficientStatement`, and `chamberInversion`, which proves
`ChamberInversionStatement`; both are imported through the module
`Langlands.Stabilization.Local.ChamberInversionProof`. In place of moving a
contour along a segment, the Lean proof uses the independence of the
coefficients from the admissible shift for a fixed direction.

## Integrability and signs

`Spectral.ClearsAt.integrable` proves integrability of every coefficient on
the contour at a shift $\nu$ admissible for a direction $w$ and a list of
factors clearing the denominator at a height $y$. Regular functions are
continuous along the contour, by induction on the generated algebra
(`continuous_regular_on_contour`). On the contour the denominator does not
vanish (`DeepShift.nonzero`), so the coefficient at $y$ is the continuous
quotient of the numerator by the denominator. The coefficient at another
height $x$ is the coefficient at $y$ multiplied by the monomial at $y$ and
divided by the nonvanishing monomial at $x$. The imaginary torus is compact
(`FullLattice.compact`), so a continuous function on it is integrable.

`lift_deep` compares a direction $w$ of an ambient chamber $P$ with a
direction $v$ of $Q=P\cap S$. Each exponent in a list on the coroot rays of
$S$ is a positive multiple of a nonzero projected root $r$ of $S$. The regular
point defining $P$ pairs nontrivially with $r$, and according to the sign of
this pairing either $r$ or $-r$ lies in $P$, hence in $Q$, using that $S$ is
closed under negation. So $w$ and $v$ have the same strict sign on the
exponent, and a shift admissible for $v$ on this list is admissible for $w$.

## Restriction at a fixed shift

`chamberSum_restrict` takes ambient shifts $\nu_P$ admissible for the
directions $w_P$ and shifts $\nu'_Q$ of the subarrangement admissible for the
directions $v_Q$, all relative to one list of coroot factors of $S$ clearing
the denominator of $\varphi$. By `lift_deep`, $\nu'_{P\cap S}$ is also
admissible for $w_P$, and `shiftedCoefficient` with the direction $w_P$
identifies the integrals over the contours at $\nu_P$ and at
$\nu'_{P\cap S}$. Expanding `restrictWeights` and interchanging the two finite
chamber sums gives, for every height $x$,
$$
\sum_P\omega_P(x)\int\mathrm{coeff}_x\bigl(\mathrm{contour}_{\nu_P}\bigr)
=\sum_Q\Bigl(\sum_{P\cap S=Q}\omega_P(x)\Bigr)
 \int\mathrm{coeff}_x\bigl(\mathrm{contour}_{\nu'_Q}\bigr).
$$
The comparison is made height by height, before the lattice sum, so it
needs neither finiteness nor `IsPartition`.

## Eventual equalities and the descent formula

`deep_all` uses the second part of `ChamberInversionStatement` and the
finiteness of the set of chambers: eventually in $t$, every shift $t w_P$ is
admissible for $w_P$. `chamberLimit_eq` shows that `chamberLimit` equals
`chamberSum` at any admissible family $\nu$: by the independence of the
shifts in `chamberInversion`, the chamber sum along the ray is eventually
equal to its value at $\nu$, and the limit of an eventually constant function
is that constant (`lim_eq_of_eventual`). Applied with $\nu=tw$ for large $t$
this gives the eventual equality in the first part of the statement, and
applied to an arbitrary admissible family it gives the second clause of that
part. `restrict_limit` applies the same
reasoning to the subarrangement, with the shifts $t v_Q$, and identifies an
admissible ambient chamber sum with the limit for the restricted weights.

For the second part, each list $L_i$ on the coroot rays of $S_i$ is also a
list on the coroot rays of $R$ (`rays_mono`). Eventually all the ambient
shifts $t w_P$ are admissible for all the lists $L_i$ at once; fix such a
$t$. The contours then avoid all the denominators, so the hypothesis gives
$\varphi(z,1)=\sum_i d_i\psi_i(z,1)$ at every contour point.
`summand_linear` divides this identity by the monomial at $x$ and integrates
it termwise, which is allowed by `ClearsAt.integrable` for each $\psi_i$. By
`chamberInversion`, for each $i$ the weighted terms of $\psi_i$ have finite
support in the lattice variable (`finite_sum_support`), so
`finsum_sum_comm` interchanges the lattice sum with the sum over $i$, and
`mul_finsum` moves $d_i$ outside. Each resulting ambient chamber sum of
$\psi_i$ equals the limit for $S_i$ with the restricted weights, by
`restrict_limit`. The right side no longer depends on $t$, so the ambient
chamber sum of $\varphi$ is eventually equal to it and its limit is
$$
\sum_i d_i\,C_{S_i}(\psi_i).
$$
No clearing list for $\varphi$ itself and no separate convergence argument
for the left side are needed.
