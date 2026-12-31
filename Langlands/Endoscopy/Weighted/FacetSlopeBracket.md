# The graded Lie action

For a chart normalized by the words, under the prime and rank hypotheses of `FacetIndexBounds`, `integralBracket` shows that brackets of vectors of depths at least $d$ and $e$ have depth at least $d+e$ at every position.

The proof expands the vectors into toral and root coordinates. The toral bracket is zero and a toral vector acts on each root by evaluation, by the tangent character formula `PinnedOrbit.toral_bracket`. For roots with sum a root, and for opposite roots, `FacetSplitChartRelations` compares the bracket with a split model normalized by the same words. The resulting integral coefficients have nonnegative valuation. A remaining pair has zero bracket by the weight space rule and the root datum of the pinning. The valuation bounds follow by scaling and adding the components.

The depth-zero bracket therefore acts on each geometric quotient in `FacetSlopeQuotient`. The adjoint actions intertwine the resulting biadditive maps. To see that slopes add, represent pure classes using coordinate masks and impose bounds at both $p$ and $2v-p$. For inputs of slopes $s,t$ at depths zero and $d$, the two bounds for the bracket are $d+s+t$ and $d-s-t$. Every slope other than $s+t$ then has depth strictly greater than $d$ at $v$.
