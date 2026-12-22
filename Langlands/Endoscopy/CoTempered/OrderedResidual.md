# Residual transfer on ordered packet rows

In the Levi comparison for AGIKMS §1.10 and §6.3, the residual group
is tested on the component selected by the endoscopic representative.
Its match on the ordered endoscopic product can be a **sum** of
tensors. ECR2 in `ECR.ECR2Statement` gives an equality for a matched
single tensor. An arbitrary tensor expansion of a match need not come
with separate matching preimages.

`OrderedResidualStatement` is a derived criterion for using this
single-tensor relation for a residual factor. It takes the ordered image
and lifting statements and works with one ordered system of cuts, a key
and a representative. The system uses the two factors of the specified
split, in order. `toKeys` transports tests along the parameter equalities
of these factors, so the orbital equations and the packet table use
the same tests.

`Geometry` assumes the following properties.

* For the even orthogonal group every source orbit representative is on
  the component prescribed by the determinant of the chosen element.
* On supported source tests and tests supported on the product of the
  identity components, the matching relation of the table is equivalent
  to equality of the specified orbital sums.
* Every supported source test admits such a match.
* The grid of orbital values of every attained connected product in the
  tensor span satisfies `OrderedCuts.GridSpan`. This is the geometric
  spanning condition using rectangular or exchange-symmetric grids.

Under these hypotheses and ECR2 at this representative, the normalized
product of the two stable distributions gives the required value for
**every** such match (`Generic.ProductECR`). Moreover the source orbital
forms in the even orthogonal case depend only on the prescribed component.
For every supported test there is a matching sum of connected tensors,
with equality on each of the given orbital rows and the sum relation for
its length when the length differs from one. The two fields of `Result`
use exactly the orbital distributions of the given ordered cuts.

This criterion concerns the residual group alone. The GL comparison
and the paired extension on the full Levi require separate comparisons.
