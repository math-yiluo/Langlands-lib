# Invariant rows from rational Jordan pairs

For the rational calculation in Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), fix a semisimple lift $s$ and rational unipotent
representatives $u_b$ in the descendant. The ambient representatives are the
Jordan products $p_b=s u_b$, using the rational inclusion of the descendant.

`InvariantTerm.RawComparison` is the input from the raw coefficient formula of
*A stable trace formula I. General expansions*, (2.4), with the measure change
shown explicitly. For each $p_b$ meeting the outside levels, it requires an
ambient quotient measure $m$, a nonzero orbital ratio relative to the ambient
basis, and a nonzero scalar $z$ matching $m$ to the chosen measure $n_b$ of
$u_b$ as in `MatchesMeasure`. The required raw equality is

$$
 f(p_b,m) = i(S,s)\, |\operatorname{Stab}_S(p_b)|^{-1}\, a(u_b,n_b)/z .
$$

Here the weight is `invariantWeight` and the group is `RationalPair.stabilizer`
for the rational lift. The direction of the division corresponds to the
ambient orbital integral being $z$ times the descendant integral on matching
tests. The central projection (2.6) is a separate hypothesis on $a$.

`DescendantLevels.indexedRows` uses `pair_meets` to apply this comparison at
every index. It chooses the ambient measures and ratios and forms an
`InvariantRow` with raw value $f(p_b,m)$. The rational pair is recovered by
definition, and `pairOrbit_block` shows that the orbital label lies in the
required block. The finite enumeration comes from the representative system
at $S$. The constructor uses `Ratios.normalize` for the pure rows and
`DescendantLevels.projection` for their coefficient projection. It takes the
rational and local transport conditions on these normalized lifts as hypotheses,
along with the level, character, elliptic and unipotent inputs for those results.
It does not establish the raw formula or those transport conditions.
