# Extending ECR2 at a chosen source packet

AGIKMS, ECR2 on p. 22 and the application of endoscopic transfer in
Appendix D.3, pp. 183–185, motivate this auxiliary result. In the ordered
packet table one can compare distributions on a product group, whereas
the formulation `ECR2Statement` tests matching with one decomposable
function at a time. `OrderedProductStatement` gives a criterion for the
two formulations to agree. It allows any source packet \(L\) at the
specified parameter, in particular the one for a chosen Whittaker datum.
The endoscopic packets and transfer remain those of the given split.

Fix a table key \(x\), a sign \(s\) and the transfer \(D\) there.
`ProductECR` asserts equality of the weighted distribution of \(L\) on
each admissibly supported source test and the tensor product of the stable
distributions on any matching Schwartz–Bruhat function supported on the
two identity components. It is equivalent to `TensorRelation` for **all**
finite lengths, including length zero. At length \(n\) the product test
is a sum of \(n\) supported pure tensors. Only the sum has to match the
source test. At length one this is ECR2.

For ordered cuts \(Y\) assume `ProductRows Y`. For each admissibly
supported source test \(f\) this has two parts.

* If a product test with the indicated support matches \(f\), its
  transport to the factor keys matches \(f\) in the orbital rows of \(Y\).
* If the rows match \(f\) with the image of a single pair of factor
  tests, then this pair matches \(f\) for \(D\).

Assume also `Y.GridSpan`. The grid of each connected product in the
orbital image must lie in the span of grids of connected products of the
rectangular or exchange forms specified in `Classification.OrderedImage`.
Under these geometric hypotheses `ProductECR` is equivalent to ECR2
alone. This result does not establish the grid hypothesis for a given
transfer.
