# Positive central coordinates of the two joint adelic tests

`kpJointFullLinearTest` multiplies an arbitrary joint function $a$ of the infinite matrices by the restricted product of the ordinary finite factors. At the point with split coordinates $(t,g)$, its value is `kpJointLinearTest` at $g$ with source `splitTranslate a t`. This is `kpJointFullLinearTest_split`. The scalar section is trivial at the finite places.

For a matching family satisfying `MatchesSplitScalar` at every infinite place and finite factors satisfying `kpJointFiniteData`, `kpJointFiniteData.fullCoverTest_split` expresses the full covering test at split coordinates $(t^n,g)$ as `kpJointCoverTest` at $g$ with the **same** translated source.

First `exists_kpJointSplitLift` restricts the continuous lift of the determinant-norm section to the pure archimedean subgroup. Its projection at every finite place is the identity, and the image of the lift is the subgroup divided out on the covering side, so the split coordinates of the lift are $(t,1)$. Thus the argument of the covering test is a product of a pure archimedean element and the representative at $(1,g)$. For such products `fullCoverTest_mul_infinite` chooses a local family representing the archimedean element and inserts identities at all finite places. This leaves the finite product unchanged and reduces the assertion to `jointTransfer_splitTranslate`.

These are pointwise formulas before split-centre integration.
