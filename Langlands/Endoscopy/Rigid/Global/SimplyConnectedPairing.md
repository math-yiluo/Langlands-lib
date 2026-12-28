# The simply connected correction term

In Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.1 and Proposition 4.4.1, the correction is $\langle z_{\mathrm{sc},v},\dot y'_v\rangle$. `CoverDiagram.scPair` uses the actual central kernel in the simply connected cover and the specified adjoint quotient. Semisimple perfectness and the identity cover of a simply connected group give its derived cover data. `scPair_valid` uses the scheme-theoretic and geometric kernel computations in `CoverCenters`.

`ScPlusAt` denotes the complex plus center on the completed pair. `correction` takes a global rigid cocycle on the simply connected cover, localizes its class and evaluates `placePairing` against the given element of this center. This is the positive exponent of the correction as written in the proposition. The cocycle used here precedes pushforward to the quasi-split group.

The correction is multiplicative in the central element and is one for either the unit dual element or the unit global lift. Changing the localizing maps does not alter it, by vanishing of local band cohomology and the comparison modulo central coboundaries.

Given a global duality family compatible with localization, `correction_finite` proves that only finitely many corrections can be nontrivial for arbitrary place-dependent elements. `correction_product` gives product one for a diagonal element. Multiplicativity and finite support then give `correction_mul_diagonal`, invariance of the product of corrections under a common diagonal change. These assertions concern the correction term alone. Local cancellation with the change in the normalized transfer factor is a separate question.
