# Tame bases at a common rational special position

`exists_admissible_bases_of_special` separates the choice of the common
special position from the denominator and integral model conditions in
`FacetSpecialStatement`. It assumes a common rational position special in
both charts, together with the prime, rank, normalization and realization
hypotheses of `FacetSpecial`.

By `specialTameStatement` in `FacetSpecialTameProof`, specialness in the
first chart already ensures that all root values have denominators prime to
the residue characteristic. `exists_tamePoint_of_tame_roots` in
`FacetShiftProof` chooses a point tame on the full character lattice with
those same root values. The position equations are unchanged, and depth zero
has denominator one. This proves admissibility.

The lemma `Chart.Special.of_root_eq` follows directly from `FacetBase`.
Agreement on the roots gives equality of all root thresholds and hence of
the geometric split bounds. The predicates `Fixes` agree, so the generating
sets for `reflectionGroup` agree as well. These are the only ways the point
enters `Special`. Thus both specialness assertions hold at the new point.
Finally `Chart.Special.base` in `FacetFullFixerModel` supplies the
two bases independently, each with the full fixer as its integral point
group.
