# Terminal degrees and determinant partners in a swapped row

`OrderedTerminalStatement` is a consequence of the signed Euler formulas in `ComponentSingle` and the determinant description of the residual spectrum. It supplies the terminal comparison used for the scalar relation on even orthogonal groups.

Fix an index-two subgroup, a signed terminal complex, split center ranks and a Haar measure on the subgroup. Suppose two labels satisfy `ComponentEuler.LabelTerms` in degrees $m$ and $n$ respectively. These hypotheses include exactness below the specified degree, vanishing of higher terms, admissibility, the rank equation, the two virtual character expansions and the computation of the assigned character. If the input representations become isomorphic on the subgroup, then $m=n$, and the two labels satisfy `TerminalDeterminant.Pair` for the same complex and correction.

For an old row `X.old`, `OrderedTerminal.Terms` asks for these label computations separately on every occurrence with common complex, ranks and measure. With regular Haar measure on the full group, every pair of occurrences whose original labels are related by a spectral determinant twist then satisfies `TerminalDeterminant.Pair` in the group coordinates of the swapped row.
