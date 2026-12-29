# Extension to the disc by a norm from one tame branch

`Langlands.Ngo.Hitchin.tameBranchExtension` proves
`Langlands.Ngo.Hitchin.TameBranchExtensionStatement`. It supplies the
extension test in `NeutralKernel.Support.Disc.HasTameSheet` when the
specified lift comes from a clopen integral branch. The branch, rotation,
deck action and neutral norm are inputs to the result.

For $A$ the integral closure of $k[[t]]$ in $F$, the map from
$\operatorname{Spec} A$ to the cover defines a lift over the disc. Its map
into the pullback cover is `branchInclusion`, so the two immersion
hypotheses make the branch clopen. Equality of the underlying scheme maps
identifies the given lift and projection on $\operatorname{Spec} F$ with
restriction of this branch and the canonical map to the puncture.

The latter map is an epimorphism. The field extension $k((t))\to F$ is flat
and induces a surjection on spectra, and the epimorphism passes to the slice
category. The evaluation map on global sections is injective by the affine
global sections isomorphism.

The proof now applies `extend_of_sheet_units`. Its support condition follows
from `branch_units`, which extends each integral unit by one off the chosen
branch. The norm of the resulting basis columns recovers the original
character by `branch_product` applied to its equivariant root of degree
$\operatorname{ord}(h)$. Equality of characters on the chosen sheet detects
equality of loops in the neutral fixed group, giving the required section.
