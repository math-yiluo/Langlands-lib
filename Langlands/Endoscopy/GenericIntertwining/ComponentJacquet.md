# Jacquet integrals on the open component

In AGIKMS (arXiv:2410.13504v3), §1.8 and the proofs of Lemmas 2.1.4–2.1.6,
restriction to the connected group relates the Jacquet functionals on the full
induced model to those on the individual Levi constituents. The formulas here
allow one projection for an irreducible restriction or two projections for a
conjugate pair. They also work for finite sums with a common constituent carrier.

Let $H$ be an open subgroup containing the radical, $U$ and the chosen long
representative. `Component.partCell` takes the opposite subgroup and integration
domain inside $H$ and pushes the given Haar measure along the canonical
identification. `partChar` pulls back the character. For a Levi intertwiner $T$
from the restricted action to $\sigma$, `project_integral` equates absolute
convergence with specified value on the projected section and on the full
section with inducing functional $\omega'\circ T$. The measurable equivalence
identifies the integrands, including the inverse character. `project_sum` adds
these integrals by finite linearity.

Suppose $\omega=\sum_i\omega'_i\circ T_i$ where the linear maps of the $T_i$
are constant along the complex parameter line. Assume `JacquetCell.Continues`
for the full model and all projected models, on a common open connected set
with a common nonempty open integration region. Then `project_continues` gives
$$
\Omega_z(f_z)=\sum_i\Omega'_{i,z}\bigl((T_i f_z)|_H\bigr)
$$
for flat sections throughout that set. Indeed `project_flat` makes the sum
analytic there and the integral identity gives equality on the integration
region, so the analytic identity theorem applies. `project_zero` uses the
flat lifts at zero to get equality for every section at zero. The existence of
continuations and the decomposition of the inducing functional are hypotheses.
