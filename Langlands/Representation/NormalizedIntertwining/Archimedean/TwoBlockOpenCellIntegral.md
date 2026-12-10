# Continued two-block integrals from rectangular determinant tests

`TwoBlockOpenCellIntegralFor` converts the continuation of smooth compact rectangular tests into continuation of the two-block open-cell integral. The input is a smooth scalar family on invertible matrices that is constant on each lower row fiber. It has a specified transformation under changes of lower row basis. The determinant power and the test weight cancel this transformation on the given right half-plane.

The proof uses a compact cutoff with constant positive average over each full-rank lower row frame. It descends the cut-off family to rows and pulls it back to square and rectangular coordinates. Evaluating at \((A, AX)\) and multiplying by the determinant weight leaves the original section times the cutoff evaluated at the frame after multiplication by \(A\). Integrating first in \(A\) gives the constant cutoff average times the open-cell integral. Dividing the entire test continuation by this constant gives the required continuation and the product integrability also implies absolute convergence of the open-cell integral on that half-plane.

This is the cutoff and integral comparison underlying the determinant reduction in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, formula (5.1), pp. 252–254.
