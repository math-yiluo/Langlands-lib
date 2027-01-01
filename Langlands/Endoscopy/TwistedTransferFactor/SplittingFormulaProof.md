# Proof of the comparison in pinned coordinates

`splittingFormula` proves [SplittingFormulaStatement](SplittingFormula.md). Apply `Splitting.root_transport` to the two frames using the Weyl action of the canonical representative from `titsAction`.

The image of the pinned torus product under $e_X$ is $P.x$ by `Splitting.map_product` with the identity indexing equivalence and the evaluation formula for a composite cocharacter. In the [ambient formula](SplittingPathProof.md), conjugation by $h_X$ takes this product to the image of $P.x$. Cancel the adjacent factors $h_X^{-1} h_X$ to get the corrected representative. Equality of translated endpoints gives equal cosets. The uniqueness clause of `titsAction` gives equal labels, and the corrected expression followed by injectivity of the maximal torus inclusion gives equal values.

On the diagonal, let $\delta$ be the pinned permutation induced by $\sigma$. Applying $\sigma^{-1}$ to the root transport identity shows that $\delta^{-1} w^{-1} j$ maps to $\sigma^{-1}\beta_{X,j}$ under root transport. The index is unique by injectivity of the root map and invertibility of $e_X$. Since $\delta$ preserves the base, the sign of this index is the sign of $w^{-1}j$. This proves equality of the two predicates in the products. The factors agree by `Splitting.eval_eq`.
