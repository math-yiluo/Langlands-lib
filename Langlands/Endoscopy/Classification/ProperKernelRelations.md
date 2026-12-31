# At most one kernel test per added block

For a Levi presentation $p$ with $t$ added general linear blocks, `kernelChecks` is a finite subset of the kernel of the [normalizer component map](NormalizerGroup.md). Its elements square to one and its cardinality is at most $t$. For any monoid homomorphism $\rho$ from the normalizer, `kernelChecks_iff` identifies triviality of $\rho$ on this set with triviality on the full component kernel.

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3, §1.10, pp. 29–30) describe the normalizer and its component map, then formulate the local intertwining relations on p. 31. The bound on the number of tests follows here by a combinatorial reduction of the [reflection relations](ReflectionDescent.md).

Choose one index (`pivot`) for each distinct added block. For every other index use the transposition interchanging it with that chosen index. At the chosen index $j$, use the following `pivotRelation`.

* For a block outside the good type, use the sign change at $j$.
* For a good block already present at an index $k$ of the residual parameter, multiply that sign change by the residual generator at $k$.
* For a new good block, use the identity.

Remove the identity and duplicates. The corrected sign change belongs to the kernel because the two generators have equal component image of order dividing two. The two factors commute and square to one. Equal residual blocks give equal residual generators, so the choice of $k$ does not matter.

To prove sufficiency, the transpositions through a fixed index give all swaps of equal blocks, by conjugation. Hence the [permutation calculation](BlockSwaps.md) kills all block permutations under $\rho$. The swap relation then gives the same image for reflections at equal blocks. The remaining tests force triviality for bad reflections and equality with the residual generator for retained good reflections. `reflectionRelations_iff` now applies. Necessity follows from membership in the kernel. The argument concerns homomorphisms defined on the whole normalizer.
