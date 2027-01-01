# Open-cell maps on finite-length objects

Use the finite-length categories `Connected.Finite.Reps` and functors of
`Connected.FiniteParabolic`. Choose the opposite parabolic by the same
`standardCocharacterForDuality` as in those functors. For each standard Levi,
`Finite.cellUnit` and `Finite.oppositeCellUnit` are the restrictions of the
two rational chart maps to finite-length objects. These maps exist without
any hypothesis on second adjointness. They have respective targets
$r_{\bar P} i_P$ and $r_P i_{\bar P}$ in ordinary composition order.

With `CellSecondAdjunctionStatement` at the indicated universes,
`Finite.cellSecondOf` and `Finite.oppositeCellSecondOf` restrict the chart
adjunctions from `standardCellComparisonOf` and `oppositeCellComparisonOf`
in `Connected.RationalStableCell`. The two `_unit` lemmas identify the units
as precisely the preceding open-cell maps. The `_counit` lemmas identify
the counits with `cellCounitOf` and `oppositeCellCounitOf`, defined by taking
the components of the respective chart counits on finite-length objects.

This is an internal restriction calculation. For smooth functors preserving
finite length, the restricted transformations have the original components
by `ObjectProperty.homMk`. Restrict the adjunction with
`Adjunction.restrictFullyFaithful` along the finite-length inclusions. The
functors commute with inclusion by definition, so the comparison isomorphisms
are identities. Mathlib's formulas `map_restrictFullyFaithful_unit_app` and
`map_restrictFullyFaithful_counit_app` therefore simplify to the corresponding
original maps. Full-subcategory extensionality proves the two equalities of
natural transformations. The unit calculation uses `inChart_unit` to replace
the original smooth unit by the specified Haar-normalized map.
