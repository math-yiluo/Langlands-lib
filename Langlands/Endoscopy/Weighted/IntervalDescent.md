# The ordinary germ from unit integrals on both Levi intervals

`InductionRows.descent_of_intervals` is a conditional construction of
the ordinary expansion for an invariant cut. The weighted limit and
restriction of the center are those of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196 and II.1.7, pp. 199–203. The construction uses the unit test
and compatible quotient measures in `HeightOrbit`. It yields `UnitDescent`
and an `Expansion` with the given unshifted scalar for every geometric
distribution in the source orbital space.

## The two ordinary families

`RootList.Normalized` requires a realization of the shifted ordinary
values by unit integrals, including the two quotient charts of
`RootList.OnOrbit`, and the definition of the unshifted scalar by
`limUnder` of the signed sum over the interval. It does not assume
convergence of the sum. `Normalized.moving` gets convergence and the
moving integral description from `OnOrbit.normalization`, retaining the
latter for use with the unit integral graph.

At a point measure $\gamma$ in the source and an upper Levi $H$, use
`originalRootList` with the scalars of the original row. For each
intermediate $R$ the ordinary value is $J_R^H$ on the induction of the
shift of $\gamma$. The unshifted scalar is the original form at $H$
on $\gamma$. The interval includes its bottom, where the coefficient
is one.

For $\bot<L\le H$, `Stages.intervalPoints` uses `inducedRootList` and
the given scalar function $d$ of the restricted character. For a point
$\eta$ of the target of induction to $L$, each ordinary value uses the
shift of $\eta$ on the center of $L$ and induction from $L$ to $R$ in
stages. The normalization is imposed on $J_L^H(\eta)$.

## Induction on the interval

`Stages.IntervalTests` assumes centralizer root data only at $H$, generic
paired orbital formulas, unit slice data at shifts on the second center,
and a vanishing test. The latter tests the source point integral against
lifts of constant terms when the target test vanishes at the chosen
points in the appropriate class belonging to `intervalPoints`.

`detected_value_iff` and `center_of_detected` convert this test into a
finite expansion of the induced distribution by those points.
`factors_of_upper` applies the twisted root comparison at $H$ to get
the projected vector formula at every $R$ between $L$ and $H$. Together
with the original coefficient formula, the induced signed basis and the
flat calculation, this gives `RestrictedBases` throughout the interval.
`partner_characters`, `pair_shift` and `sliced` give the remaining
restriction, orbital and slice conditions.

For each selected point, `movingPoints_subset` gives membership in the
unit integral graph. The induction and translation maps agree with
those of the finite expansion. `coefficient_eq` identifies the induced
coefficients. The graph theorem gives both the span condition and the
limit with the stated scalar. These prove `InducedOrbits`.

## Scope

The source generators must be exactly the range of the chosen relevant
point measures. The theorem uses the indicated motion of the orbital
classes, unitary characters, the topological hypotheses on the class
spaces, a characteristic-zero nonarchimedean local field with residue
characteristic greater than five, an exponential bound with dimension
parameter at least the number of absolute roots, `LeviSeparationStatement`
and `TwistedRootRestrictionStatement`. Separation applies at both centers.
Finally `descent_of_points` combines the original unit pairs and the
induced families to obtain the expansion with `coordinateRadius`. The
geometric input to the charts, the ordinary normalizations, the paired
and sliced formulas and the vanishing test are hypotheses. This result
concerns the ordinary form, prior to the stable and endoscopic sums.
