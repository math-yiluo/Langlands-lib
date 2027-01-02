# Joint normalization for graded p-adic chambers

`PairAssembly.WeylWeights.PadicGeometry` collects the matrix inputs for
one route to the joint normalized operator in the comparison of AGIKMS,
Theorem 1.8.1 and §§2.1–2.3. The determinant [heights](PadicHeights.md)
use the given weights and residue base. Each compact subset of a
standard radical must lie in a compact subgroup. Parabolics with the
fixed Levi must satisfy the [cone description](AdjacentFace.md) and
be [cut out by integral gradings](GradedWalls.md).

For an [unramified gallery](UnramifiedGallery.md), `detected_of_padic`
uses the signed chambers and the grading criterion to show that every
ordered adjacent pair loses a weight. `walls_of_padic` assumes
`AdjacentFaceStatement` and [`PadicFaceWallsStatement`](PadicFaceWalls.md).
The former gives common integral faces from the cone description,
chamber distance and weight partition. At each adjacent pair, a lost
weight guarantees a determinant index, as required by the latter
statement. Continuity of the height follows from the open compact
subgroup in the height data. The order homomorphism, torus parameters
and exponent comparison all come from the same `PadicHeights` witness.
These inputs give the height wall and vanishing of the indicated
exponents on its kernel. No global nonemptiness hypothesis on the
index type is necessary.

Under those two face statements, `joint_of_padic` now applies the
[detected wall comparison](DetectedWalls.md) to obtain a joint
normalized value at zero. `padic_ordinary` and `padic_exceptional`
deduce the ordinary and exceptional Whittaker equations for
`jointOperator`. They retain the assumptions on the unramified gallery,
Jacquet line, transport, inversion list, standard Levi and matched
window changes. In the exceptional case the line is for the residual
lift on the transported representation, and the target functional
includes transport by the conjugator. In both proofs the two window
ratios agree because each equals one.

Separately, `MatrixGeometry.of_padicHeights` gives the input to the
[common parabolic comparison](DeterminantGallery.md) from the same
height and standard radical conditions when the root Levi and common
parabolic hypotheses of that comparison are available. The compact
subgroup property passes to all the radicals by conjugation.
