# Full fixers in a rational Levi subgroup

`leviInclusion` proves `LeviInclusionStatement` in
`Langlands.Endoscopy.Weighted.Facet`. For a position \(v\) and a rational
Levi inclusion \(l\) as in the statement, it gives
\(l(L(F)_v) \subseteq G(F)_v\).

Let \(g\) fix \(v\) in the Levi chart. By `Chart.carries_self_iff`, \(g\)
carries \(v\) to itself. Apply `subsystemBounds` from
`FacetSubsystemBoundsProof` with both positions equal to \(v\). This uses
the prime and rank bounds, the normalization and realization of the ambient
chart, and its restriction to the Levi chart. For every depth \(d\) and
every **ambient** Lie algebra vector \(X\), the resulting equivalence says
that \(\operatorname{Ad}(l(g))X\) satisfies the split bound at \((v,d)\)
exactly when \(X\) does.

`Chart.fixes_map_of_bounds` combines this equivalence with the vanishing
of the character heights. Indeed, the height of \(l(g)\) on an ambient
character equals the height of \(g\) on its restriction, which vanishes
since \(g\) fixes \(v\). This proves the full fixer condition. The
subsystem theorem applies to the chart restriction alone, so the proof
does not need to choose a parabolic factorization of \(l\).
