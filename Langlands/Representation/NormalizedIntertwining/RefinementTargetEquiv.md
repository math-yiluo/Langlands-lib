# The target equivalence for refinement of normalized induction

The target of the coarse intertwiner can be refined by applying induction in
stages to its permuted block data. The resulting block list is the target of
the refined permutation. This identifies the target spaces used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.8 and §I.10.

`refinementTargetEquiv` applies `refinementSourceEquiv` to the permuted coarse
shape. At the index of an inner block of this shape, the inverse refined
permutation recovers the original outer block and the same inner block.
Transport along these identities identifies the block representations and
exponents with the permuted flattened data.

`refinementTargetCoefficientEval_reindex` compares the source and target
coefficient maps. Regrouping the coefficients as a single tensor indexed by
outer and inner blocks reduces the comparison to pure tensors. The lifted
permutation reorders their outer indices and preserves the inner indices.

`refinementTargetEquiv_eval` shows that evaluation applies a fixed linear
coefficient map, independently of the unramified parameter.
`compactRestriction_refinementTargetEquiv` specializes this formula to the
maximal compact subgroup. Together with `inverseCompactChart_apply`, it gives
fixed maps on compact restrictions in both directions.

[Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*](https://numdam.org/item/ASENS_1989_4_22_4_605_0/)
