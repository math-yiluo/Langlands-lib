# Derived linear sections and the Frobenius pullback comparison

For a map to a separably closed point, `linearDerivedSectionsIsoPoint`
expresses derived linear sections as ordinary derived pushforward followed by
exact linear sections at the point. `gradedHomIsoLinearSections` uses the
comparison with point sections and the homology isomorphism for an exact
functor to compute the point grade in this model.

For the carrier of an adic sheaf in degree zero, the derived equivalence with
condensed modules and the comparison of linear sections give
`adicSectionsSingleIsoPoint`. The proof of
`adicSectionsSingleIsoPoint_pullback` starts with the underived pullback
identity on module sections. It transfers that identity to linear sections,
uses `rightDerivedSectionsOverExact_pullback`, and identifies derived inverse
image of a module in degree zero with its ordinary inverse image in degree
zero. Naturality then inserts the map of adic sheaves from the direct image
along the inverse isomorphism. The result gives the action on derived adic
sections by direct-image transport followed by the same map of sheaves.

These are the ordinary pushforward steps of the cohomology comparison of
Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
The identifications are derived from the `weil-conjectures` equivalence of
adic sheaves and condensed modules and its direct-image compatibility.
