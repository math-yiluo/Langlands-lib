# Weyl composition from scalar entry integrals

For a lift with representative $a$ from $\chi$ to $\psi$,
`RationalWeyl.EntryChart` gives a triangular parametrization of
$N_\psi\cap aN_{-\chi}a^{-1}$ by finitely many scalar coordinates. The
level condition tests membership in the chosen open subgroup coordinate
by coordinate. `EntryChart.coordinates` uses the Haar and regrouping
lemmas of `RootEntries` to form measured root coordinates on this actual
subgroup with the Borel structure.

`EntryChart.Integrates` evaluates an operator by integrating
$f(a^{-1}u(x)g)$ over the product of the scalar measures in the chart.
`coordinates_iff` identifies this smooth weak integral with the subgroup
integral by the measurable equivalence underlying the parametrization.

`Positions.eq_comp` proves the operator identity
$J_w=\operatorname{Ind}(\mathrm{align})\circ J_b\circ J_a$. It assumes
positions of the representatives, block pairings for a maximal move, the
level hypotheses with $b$ in the level, three entry charts based on the
same scalar data, smoothness and three entry integral formulas. It invokes
`Positions.calibrated` after changing variables in each integral. The
measures of the three subgroups are determined by the scalar data.

This reduction for AGIKMS, arXiv:2410.13504v3, §1.2 p. 17, §1.7
pp. 23–24 and §2.3 p. 41 is valid for any common additive Haar measure
on the field. For the pinned normalization one must use the corresponding
root charts and the self-dual measure. It does not prove convergence.
