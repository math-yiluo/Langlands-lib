# A simple quotient criterion for the real segment line

`realSingleSegmentHeadReduction` derives `DiscreteSeriesSegmentDiagramAtPointStatement` from `RealSingleSegmentHead k δ d` for all parameters. The latter is a hypothesis. It concerns a unitary discrete series block $\delta$ of $\mathrm{GL}_2(\mathbb R)$ with parameter induced from $d$, and the paired segment line of `RealSingleSegmentCohomology`. In degree `Q.degree`, given a cohomology module $X$ with the computed infinitesimal character, the hypothesis requires irreducibility of $X$ and a nonzero intertwiner to $X$ from

$$
\delta[k/2]\times\delta[k/2-1]\times\cdots\times\delta[-k/2].
$$

This module of compact-finite functions is `descending k δ`. The hypothesis makes no reference to a chosen segment quotient.

The proof first constructs $X$ by `realSingleSegmentCohomology`. The exponents of `descending` are decreasing, so `langlandsQuotientImage` and `realReversalImage_head` give a nonzero quotient $L$ by the normalized reversing map, whose kernel contains every proper invariant subspace. For any nonzero map from `descending` to a simple module the kernel is such a subspace. Thus `factorThroughSimple` gives an isomorphism from that simple module to $L$. Apply this to the hypothesized map to $X$ and to the defining surjection to the given segment quotient $J$. Irreducibility of $J$ passes to the pair actions by the compact group identification and the spanning pure tensors of the complexified Lie algebra.

Composing the two isomorphisms in opposite directions gives a bijective intertwiner $X\to J$. Postcompose the quotient map from cycles with it. The kernel is unchanged by injectivity and the new map is still surjective and intertwines both actions. This proves `RealSingleSegmentInduction` under the hypothesis, so `realSingleSegmentInductionReduction` applies.
