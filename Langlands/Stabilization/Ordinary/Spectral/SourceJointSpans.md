# Joint measured comparisons in the stable span criterion

This applies the local and global orbital calculations of
`SourceJointProducts` to the unstable tests in Arthur, *A stable trace
formula III*, §5, Corollary 5.2(b), pp. 71–73. It is a sufficient
condition for `Radii.SpansUnstable` in `FiniteSpans`.

`JointComparison` at the enlarged discrete level requires a regular
normalization and a compatible Haar family. It also requires finite test
maps and a joint infinite map realizing the product and satisfying the
local comparisons with detecting sets of source points. By
`JointMaps.supports` this gives the regular stable row conditions.
The normalization identifies the stable kernel with the regular stable
kernel by `RegularNormalization.kernel`.

`TensorRefinement.mem_stableSpan_of_joint` takes a test whose enlargement
lies in the product span and is unstable at the enlarged level. The
product conditions just obtained, the spectra from the refinement's
`ProductDescent` and finite transport on the restricted space make the
test a generator of `stableSpan`. The identification of the restricted
space uses `MinimalProducts.restricted_eq`.

`JointEnlargement` requires a geometric enlargement with regular product
formulas and spherical units at the added places, inclusion of the
realized test space, the joint comparison and restricted transport.
Assume tensor coverage and compatibility at the original level, and the
regular kernel description there. `JointEnlargement.unstable_le` uses
`TensorLevels.enlarge_mem` for containment in the product span and
`SphericalRefinement.extendsRows` to preserve instability. Apply the
preceding generator criterion to each original unstable test.

`Radii.spansUnstable_of_joint` allows one such refinement for each
spectral label on the radius. In particular `SpansUnstable.vanishes`
applies under its additional nonnegativity and inductive vanishing
hypotheses. The measured comparisons, geometric enlargement and
restricted spectral transport remain inputs to this criterion.
