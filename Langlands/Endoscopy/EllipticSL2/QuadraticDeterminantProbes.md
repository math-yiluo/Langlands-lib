# Sampling mixed transfer by adelic comparisons on single trace fibres

The compact support theorem `SL2.OrbitalData.value_support_finite` used in `QuadraticDeterminantMatching` controls the support across elliptic traces as well as within a trace. To compare mixed tests at several rational points, one can localize the factorization hypotheses to a single point and vary the auxiliary adelic functions from one comparison to the next.

## One point

Use the trace index, adelic orbital data, presentation of the quadratic extension, selected real and finite nonsplit places, local measures, normalizations and orbit data of `QuadraticDeterminantRows`. Let $v$ be a regular rational point in the window, and let $l,q$ be finite sums of mixed group and torus tests. A `Probe` consists of an adelic group function $f$ of compact support, torus functions $h$ and coefficients $c$ on the complementary determinant classes. It requires three conditions.

1. The signed complementary sum $C$ of $c$ is nonzero.
2. For every complementary class $x$ and tuple of local orbit labels $b$, the adelic orbital integral `entry` is $c(x)$ times `localEntry` of $l$ at $v,b$.
3. The adelic torus evaluation of $h$ at $v$, multiplied by the local unit `multiplier` at $v$, is $C$ times the torus row of $q$ at $v$.

`Probe.Matches` asks for equality of the adelic torus evaluation and the signed orbital total at this point. `Probe.matches_iff` uses `total_linearCombination` and cancels the two nonzero factors to obtain exactly the mixed row equation. Full adelic matching `MatchesTori` implies `Probe.Matches` by `matchesTori_iff`. The obstruction formulation also suffices for a family of obstruction characters, by the signed component of `matchesByObstruction_iff`. These implications impose no real Haar hypothesis.

## A family of local sums

For a family $P_x,Q_x$ a `Grid` consists of the two selection properties of `MixedProductGrid` for indices $U_i$ and rows $V_j$. The row selection needs to work on support bounds containing the sums at $U_i$. Under common finite support bounds $s,u$ on the whole family, `exists_grid` selects both lists of length at most $|s|+|u|$. This selection uses the coefficient functions and pure rows alone.

`Probes` provides an independent probe at each cell $(i,j)$ for $P_{U_i},Q_{U_i}$ and $V_j$. The local family and choices of local measures and normalization are fixed. `Grid.agreement_iff` combines `Mixed.FamilySamples.grid_iff` with `Probe.matches_iff`. Thus the finitely many pointwise adelic comparisons are equivalent to `Mixed.RegularAgreement` at every index. `Grid.agreement_of_matchesTori` gives a sufficient condition using full matching for each auxiliary pair.

For an open window, a nonempty real family and Haar group measures on the real group with its Borel measurable space, `Grid.values_iff` applies `Mixed.regularAgreement_iff_value` at each index. The resulting equality of the transferred and prescribed evaluations extends to all local tuples in the window, including those with singular components. The selection theorem constructs the grid. Existence of probes with the required factorizations is a separate hypothesis.
