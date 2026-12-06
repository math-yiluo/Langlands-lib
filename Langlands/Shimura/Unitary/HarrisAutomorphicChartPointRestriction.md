# Chart restrictions of Harris automorphic forms at arbitrary normalized points

Module `Langlands.Shimura.Unitary.HarrisAutomorphicChartPointRestriction`.

The module `HarrisAutomorphicChartRestriction` restricts fixed-level forms
to the real unitary lattice quotients at the chosen representatives of the
normalized adelic chart index. This module allows an arbitrary normalized
adelic point \((s,g)\), so later constructions can choose their own
representatives.

`normalizedChartLatticeAt` is the unitary lattice `chartUnitaryLattice` at
the Harris matrix coordinate \(t\) of \(s\) and the finite point \(g\).
Let \(j\) be the inclusion of the real unitary group into the real matrix
similitude group. `harrisAutomorphicChartRestrictionAt` sends a fixed-level
form \(f\) with positive real central character \(\chi\) to the function
\(u\mapsto f(\operatorname{chart}^{-1}(t j(u)),g)\). The function descends
to the left quotient by the lattice. Conjugation identifies the left lattice
action with rational left translation followed by a change of the finite
coordinate within its right \(U\)-coset. It is smooth because local smooth
extensions of \(f\) compose with the real matrix exponential in the unitary
charts. `harrisAutomorphicChartRestrictionAt_apply` records the formula.
`harrisChartForm_finite_mul` and `harrisChartForm_rational_mul` state the
invariance of fixed-level forms under the level and the rational diagonal.

`harrisAutomorphicChartFamilyRestriction` combines the restrictions at a
family of points indexed by the chart index.
`harrisAutomorphicChartRestriction_eq_familyRestriction` identifies the
restriction `harrisAutomorphicChartRestriction` with the family restriction
at the chosen representatives.

`harrisAutomorphicChartFamilyRestriction_injective` shows that the family
restriction is injective when each point represents its indexed double
coset. Every normalized adelic point is a normalized rational translate of
such a point times an element of the open right subgroup. The finite right
component acts trivially on \(f\). Multiplying by the positive real scalar
of the rational point restores its unnormalized real component, so rational
invariance expresses the value of \(f\) through the chart restriction, up to
a nonzero factor given by \(\chi\).
`automorphicCharacterNormOneRestriction_injective` then recovers \(f\) from
its values on the normalized adelic group.

`harrisAutomorphicChartRestrictionAt_compact` shows that the restriction
commutes with the compact action, because the compact inclusion acts on the
unitary coordinate by right translation.
`harrisAutomorphicChartRestrictionAt_normOneDirectional` shows that it
commutes with real right derivatives in the multiplier kernel. In these
directions the matrix coordinate of the real exponential is the unitary
exponential and the multiplier of the exponential is one. Both derivatives
are evaluated on a path through the same unitary coordinate.
