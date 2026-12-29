# Finiteness of rational orbits in a semisimple stable class

`semisimpleReps` proves `SemisimpleRepsStatement` for a rational Lie
algebra element $x$ that has a maximal torus chart. The proof also applies
when the centralizer of $x$ is larger than the torus.

First fix one rational maximal torus $T$ with inclusion $j$. Consider all
$t\in\mathfrak t(F)$ whose image under $dj$ is stably conjugate to $x$.
If the set is nonempty, choose one such $t_0$. Extend scalars to the
algebraic closure and choose a pinning with the given torus. The two
conjugators from $x$ give a conjugator from $dj(t)$ to $dj(t_0)$.
Compatibility of the toral vector with base change transports that equation
to the split group. The theorem `conj_coord` therefore writes the character
coordinates of $t$ as a Weyl translate of those of $t_0$. The Weyl group
is finite, and both the character coordinates and scalar extension are
injective. This proves finiteness of the section in $T$.

Every member of the stable class has a rational torus chart by
`ChartCompactness.stable_chart` and `torusCharts`. Choose finitely many
rational maximal tori up to rational conjugacy. Moving the chart into one
of these tori preserves the stable class by equivariance of extension.
Thus finitely many sections account for every rational orbit. Finally,
choose one member of the original class for each of its distinct rational
orbits and index these choices by a finite ordinal. Equality of the orbits
proves the uniqueness condition on the representatives.
