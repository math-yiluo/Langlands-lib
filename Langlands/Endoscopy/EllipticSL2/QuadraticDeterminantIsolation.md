# Isolating a mixed regular comparison

Fix the adelic SL₂ orbital data \(M\) and a quadratic presentation
\(p(E)\) over a number field. Use the settings of
`QuadraticDeterminantProbes` and `QuadraticDeterminantRows`. The real
places \(r\) are distinct, the finite places belong to a finite set \(S\),
and the radicand is nonsquare at every selected place. Use the given
finite local choices \(N\), quotient data \(O\), real units \(a,t\) and
real group and torus measures \(\mu,dt\).

For a regular row \(v\), a source combination \(l\) and a proposed
target combination \(q\), a `Probe` already requires a compactly supported
group function, a nonvanishing signed sum on the complementary determinant
classes, the entry factorization, and the scaled torus evaluation at
`point v`. `Probe.Isolated` adds the following conditions.

* The group function is continuous and its elliptic orbital integrals
  vanish at every trace other than that of \(v\).
* The complementary coefficient is the characteristic function of the
  identity.
* The torus functions satisfy `FiniteTests`. On every regular rational
  point except \((E,\operatorname{point}(v))\), their values already equal
  the signed orbital totals.

`exists_isolated` first applies `exists_entries` to the table
`localEntry` for \(l\). This fixes the group function independently of
\(q\). The complementary signed sum equals one by `Selection.outside_unit`.
For each \(q\), let \(y\) be its linear combination of `Mixed.rows` at
\(v\), and \(m\) the nonzero `multiplier` at \(v\).
`exists_matching_except` prescribes \(m^{-1}y\) at the distinguished
point and matches all others, including the inverse point of the same
trace. This proves the required scaled evaluation.

`Probe.Isolated.matchesTori_iff` reduces the entire `MatchesTori`
condition to `Probe.Matches` at that one point using the determinant
description of matching. For any representatives and characters satisfying
`IsObstructionFamily`, `Probe.Isolated.obstruction_iff` gives the same
equivalence for `MatchesByObstruction` with the group function itself as
the stable test. Its stable comparison holds by reflexivity.
`Probe.matches_iff` identifies the remaining equation with equality of the
two regular row combinations.

`exists_isolated_grid` applies the construction separately at each pair
of selected indices. For fixed indices and source family the resulting
group functions work for every proposed target family. If the selections
satisfy `Grid` for both families, `Grid.matchesTori_iff` uses
`Grid.agreement_iff` to identify matching in every cell with regular
agreement throughout both families. When there is at least one selected
real place, the real group has its Borel measurable space, each \(\mu_i\)
is Haar and the finite domain \(W\) is open, `Grid.obstruction_iff_value`
uses `Grid.values_iff` to identify the analogous obstruction comparisons
with equality of the transferred and proposed values at every local row
and every real tuple, including singular coordinates.

These are auxiliary continuous tests for detecting equality. Their
construction permits a separate group function in each cell and places
no smoothness or translation requirements on it. The comparison for a
fixed global transfer family additionally needs its own orbital identities.
