# The two differences on the projected component tuple

`UnitaryTuple I t` assembles the connected calculations of
`UnitaryExpansion` at the level and radius of the ordinary invariant
and discrete forms. The formulas are those of Arthur, *A stable trace
formula I*, §3, (3.6), (3.11)–(3.16), pp. 40 and 45–50, summed over
the global components. The two subtractions are used in §10,
pp. 143–145. The summands retain the component Weyl ratios and measures
of `UnitaryExpansion`. There is no further factor on the finite sum.

Each operator comparison must use the same maps on tests for invariant
descent as `I`. At the ambient Levi the discrete component and level
must agree, after transport, with those of the given `DiscreteSystem`.
`unitary` sums the unitary integrals on the component tests as a complex
linear form.

`weighted_eq` uses equality of the descent maps to identify the two
invariant recursions, then sums the connected differences. It gives
$I_t-I_{t,\mathrm{unit}}$ as the sum of the proper invariant integrals.
For `induced_eq`, the test transported to the ambient level and then
to the discrete labels agrees with the original component of the
tuple. Eliminating the group, component and level equalities identifies
both the projected discrete evaluation and the estimate on the lift.
With that estimate and the spherical trace identity `TraceAt`, the sum
of the diagonal terms is therefore `discreteAt D L t` and the unitary
term minus this trace is the sum over proper inducing measures.
`expansion` combines the two identities.

This decomposition assumes the inducing and comparison data and
concerns the ordinary spectral terms on a fixed level.
