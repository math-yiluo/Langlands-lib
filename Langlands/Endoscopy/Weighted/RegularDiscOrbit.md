# The local Picard orbit of a regular characteristic arc

Take a disc in the curve family and a reference section of the twisted
characteristic fibre on the disc. Suppose the characteristic arc lands in an
open whose entire inverse image lies in the open of a gerbe presentation
of the field action. The characteristic equation then places every field
value on the disc in the latter open. Applying this to the universal field
shows that the regular open of `fixedDatum` is the whole field space.

The evaluation of `fixedCentralizer` represents the stabilizer of the
reference section. Indeed, on each test, the two base change adjunctions
recover a group point and a centralizer point over the original bases.
`fieldEvaluation_spec` expresses evaluation in these coordinates. Injectivity
of the band map gives the monomorphism, and every stabilizing group point
lifts by the band property applied to the original field. Conversely the
centralizer fixes the section by construction.

For a smooth affine acting group and affine characteristic map, `fixedOrbit`
identifies the local centralizer Grassmannian with the entire Springer fibre
on every coefficient algebra. Smoothness of the band comes from the gerbe
presentation, and `fieldConjugacy_of_gerbe` gives smooth local conjugacy.
Apply `CentralizerFamily.fullOrbit` with the stabilizer and regularity results
above. The identity maps to the trivial modification and multiplication
corresponds to the stabilizer action by the formulas for that orbit map.
