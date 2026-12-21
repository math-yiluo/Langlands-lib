# Coefficient equations and elliptic support

`CoefficientRecursionStatement` gives the inductive step of James Arthur,
*A stable trace formula I. General expansions*, §7, pp. 92–94,
(7.1)–(7.4), using the geometric change of basis in §5, p. 75.
It works for either of the ranges in `CoefficientFamilies`. Its inputs
include the invariant coefficients, proper elliptic transfers and stable
coefficients already supplied on the auxiliary groups, with the indicated
finiteness in each part.

The first assertion gives strict descent for every auxiliary group.
`inductionRank` doubles the dimension of the derived subgroup of a chosen
component and adds one in the non-quasi-split case. `Smaller` makes the
comparison for every pair of components. The equal-dimension case of
`AuxiliaryTransfer` includes the quasi-split inner form condition.
The next assertion identifies each proper term on matching tests under
the transfer hypothesis `Matches`.

Fix a semisimple part. For a proposed residual vector $b$, `expanded`
is the sum of the proper transfer rows with coefficients
$\iota(G,G')b^{\widetilde G'}(\delta')$, plus the transfer of $b$ when
$G$ is quasi-split. The statement asserts that this gives the endoscopic
coefficient when evaluated at `residualCoordinates`. The residual itself
is the invariant input transformed by the inverse matrix minus the sum
of the weighted unit vectors at the images of the proper pairs. In the
quasi-split case the output equals the invariant input, and the chosen
residual is the unique finitely supported vector in the part solving that
equation on every invariant index. These equalities concern the coordinate
extension of the elliptic recursion, whose admissible values are used in
the elliptic comparison.

Finally, $\Gamma_{\rm ell}\subseteq\Gamma^{\mathcal E}_{\rm ell}$.
Under `EllipticInputs` the elliptic residual is supported on
$\Delta^{\mathcal E}_{\rm ell}$ and the endoscopic elliptic coefficients
on $\Gamma^{\mathcal E}_{\rm ell}$. This leaves the further restriction
to the stable subset in Global Theorem 1 as a separate assertion.
