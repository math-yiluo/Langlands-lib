# Twisted trace of the filtered geometric terms

This module gives a sufficient filtered form of the geometric calculation in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §4.3, pp. 84–88, for Lemma 4.1.4. The principal issue on p. 86 is to count the fixed double cosets with nonzero Jacquet piece while respecting the action of the twisting operator. The induction of a fixed piece is compared with the original standard module in the twisted Grothendieck group.

`StableSeries` records an object filtration by subrepresentations stable under a linear operator. `CommonFactors` witnesses a comparison by a bijection of two such series' graded pieces with representation isomorphisms conjugating the induced operators. This permits distinct extension structures and orders. `StableSeries.Matching.trace` applies twisted trace additivity along the two series and transports each summand along its isomorphism.

`GeometricFiltration` uses an outer stable filtration on the induced Jacquet module. Each `GeometricLayer` splits its **own quotient** by equivariant inclusions and projections. The operator exchanges summands according to an involution. A moved summand has zero diagonal block by disjointness. Applying `twistedDistribution_eq_sum_diagonal` therefore keeps only fixed summands. Each of these has common factors with the original operator on the standard module. `GeometricFiltration.trace` adds the layer traces and counts one copy for each index of the fixed family.

For `GLComplex.Geometric`, these indices at a stable cut $s$ are `PairSizes.AtCut`, the signed placements of column pairs yielding precisely $s$. `PairSizes.contribution_eq` rewrites the nested sum defining the contribution as a single sum over the fibre. `GLComplex.geometric_sign` now applies `GLComplex.standard_sign` to obtain the factor $(-1)^r$ on the twisted distribution of the input representation.

The result assumes the filtered realization at each stable cut, including its fixed index bijection and common factors. The construction of such filtrations from the intertwining operators and holomorphic evaluation subspaces on pp. 85–86 is outside this argument.
