# The shifted chart on the elliptic face

`DiagramForwardEllipticFace.pinnedChart` constructs the chart used to
evaluate a shifted Lie factor on a covering Levi. It starts with a finite
torus match, a rational shift for this match, and a chosen covering point
in the corresponding stable toral class. The input also includes the
transfer roots and folding, a pinned splitting with matching tori, and
transport preserving the parameter on sums of simple coroot orbits for
the based automorphism.

The original embedding of covering roots into ambient roots is assumed
surjective. The embedding for the Levi can be proper.
`LiePinnedSplitting.pin_star` uses the action on characters and the
rational chamber to recover the full pinned action. The face therefore
supplies `small_centralizer` as well as `small_coroot`. The rational shift
already uses the two extended barred coordinates of the given match, so
both coordinate comparisons hold by definition.

This construction combines `DiagramFaceRoots`, `DiagramFiniteShift` and
`ShiftedPinnedChart`. The latter's `PinnedChart.point` and
`PinnedChart.barred` identify the toral point and the barred action for
the resulting Lie target.
