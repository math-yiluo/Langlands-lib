# Relative roots and transport of root subgroups for SU₅

Let `L/k` be a separable quadratic extension as in
[SU5SplitTorus](SU5SplitTorus.md). In `Langlands.GroupScheme.SU5`,
`mem_relativeRoots` computes the full relative root set of the inclusion there.
A character belongs exactly when it is a nonzero difference of two members of

$$
(e_1,e_2,0,-e_1,-e_2).
$$

These differences give the nonreduced system $BC_2$. Taking one weight zero
gives $\pm e_i$, opposite weights give $\pm 2e_i$, and weights on different
planes give $\pm e_1\pm e_2$.

The argument extends the rank-one calculation in
[HermitianRootUnitRelativeRoots](HermitianRootUnitRelativeRoots.md).
Base change to `L` preserves the torus weight support. The character lattice
equivalence `extend` fixes the two coordinate labels, by compatibility of
projection with the canonical base change isomorphism. Using the splitting
square, it suffices to compute the restricted diagonal roots of the special
linear group. Every such root comes from an ordered pair of distinct indices,
and the restriction formula gives the stated differences. Conversely a nonzero
difference forces the indices to be distinct, so it comes from such a root.

For any test scheme `T` over `L`, `unsplit` is a group isomorphism from special
linear points over `T` to unitary points over `T` viewed over `k`.
`unsplit_mem_subgroup` takes a diagonal root-subgroup point into the subgroup
for the corresponding difference of weights. The proof restricts the conjugation
orbit extension along the diagonal map, transports by the inverse splitting
square using [CrossTorusRootTransport](../Rational/CrossTorusRootTransport.md),
and applies [RootSubgroupBaseChange](../Rational/RootSubgroupBaseChange.md).
This inclusion requires no generation or surjectivity statement for individual
root subgroups.
