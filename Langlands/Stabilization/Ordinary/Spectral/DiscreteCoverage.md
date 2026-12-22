# Simultaneous level coverage for the discrete trace

Arthur, *A stable trace formula III*, §9, p. 131, writes an adelic Hecke
test as a test on a finite set of places extended by the outside unit.
Here the adelic tests have the central projection of *A stable trace
formula I*, §3, (3.6), p. 40. We derive this passage for an ordinary
system `D : DiscreteSystem G` on a global $K$-group $G$, starting with a level $L$ of
that system.

`Refines L M` means $L.V\subseteq M.V$ with the same spherical level
family and the same subgroups for the central torus. `test_outside`
identifies each component's outside subgroup with the one obtained from
its finite adelic compact open. Thus `SphericalLevel.enlarges` applies to
each component. `Refines.enlarge` is the product of these linear maps.
It preserves the adelic extensions and the chosen norm-one lifts, so
`discreteAt_enlarge` and `value_enlarge` give equality of the actual
discrete traces and of each character evaluation at the two levels.

`eventually_discreteLevel` takes a tuple $g$ of norm-one Hecke tests, one
per component. For every sufficiently large finite set $V$ it produces a
refinement $M$ with $M.V=V$ and a test in `M.Tests` whose componentwise
adelic extension equals the central projection of $g$. The centre in
each component is the adelic image of the common induced torus. Hence it
is preserved under cutting down to a set of places, and the domain of
central projection is closed by `isClosed_domain_map`. These are `split`
and `closed`. Apply `eventually_adelic` in the finitely many components
simultaneously. The finite places in $V$ are `V.toRight`. Outside them
the hyperspecial and unramified conditions follow from those for $L$,
since $V$ contains $L.V$. The resulting level has exactly the original
spherical and torus data.

This argument requires an initial level and makes no assertion about
existence of the initial hyperspecial choices, about stable orbital
integrals, or about convergence of character expansions.
