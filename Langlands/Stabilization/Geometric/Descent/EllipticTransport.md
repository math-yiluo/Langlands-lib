# Elliptic coefficient comparison from an invariant form identity

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–22, compares the elliptic coefficients before and after passage
to a $z$-extension. `EllipticTransport` packages the hypotheses for the
step from invariant forms to coefficients in (2.1), (2.3) and (2.4).

The two global settings at the same set of places belong to one
`CoefficientSystem`. Assume its support inputs, matching for both lists
of proper transfers, equivalence of quasi-splitness, and the Weyl tuple
and elliptic variation hypotheses downstairs. `BasisTransport` supplies
the test map and the normalized ordinary and extended bases.
`ProperTransport` supplies the correspondence of proper data with its
dual diagrams and agreement of transfers in the stable quotient on
common auxiliary settings.

For any solution of this system, `support` obtains the support conditions
from coefficient induction. `proper_eq` proves equality of the proper
distribution blocks at every admissible part after pullback. It uses
equality of the proper sums on admissible tests and separation by local
variation.

The remaining results take as a hypothesis the equality of the
**invariant elliptic forms** on admissible tests under the test map.
The argument with the truncated distribution and proper Levi subgroups
needed to establish this hypothesis on pp. 19–20 is separate. This module
also leaves the geometric construction of the transport data open.

* `invariant_eq` applies the same separation criterion to the invariant
  blocks. `invariant` reads their ordinary coordinates, giving (2.1).
* `endoscopic` gives (2.3). In the quasi-split case the defining recursion
  identifies the endoscopic coordinates with the invariant ones. In the
  other case the endoscopic coordinates are precisely the ordinary
  coordinates of the proper sum.
* `stable` gives (2.4) for quasi-split groups. Subtract the proper blocks
  from the invariant blocks and read the result in the extended
  endoscopic basis. Linearity of the pullback identifies both differences.

Each coefficient calculation holds on the entire admissible part of
the indicated basis. The stable calculation uses the residual before
restricting to the stable subset, so it also compares coefficients of
unstable labels. No assertion of Global Theorem 1 on the source group
enters this argument.
