# Weil cohomology and transport of adic sections

`adicWeilSections` is the derived global sections complex of the underlying
adic sheaf on the geometric fibre. `adicSectionsTransport` compares sections of
a sheaf in degree zero with sections of its direct image along a scheme
isomorphism. It derives the global sections comparison for direct image and
uses exactness of direct image along the isomorphism to identify the resulting
degree-zero complex. Naturality and the composition comparison for direct
images give the compatibility of this transport with composition.

`weilCohomologyAdicEquiv` uses exactness of sections at the geometric point and
the compatibility of derived Weil pushforward with forgetting the Weil
structure. For the Frobenius generator, the component formula for
`adicLowerStarCompGlobalSectionsIso` identifies the section map on the point
with transport by inverse geometric Frobenius followed by the Weil structure.
The composition and identity laws for transport give
`weilCohomologyAdicEquiv_frobenius` by induction on the power.

The construction is the Weil cohomology comparison in Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
It uses the `weil-conjectures` comparison of Weil pushforward with its
underlying geometric direct image and the exact sections functor on the
geometric point. The Weil structure and its iteration use the convention of
Deligne, *La conjecture de Weil. II*, §§1.1.10–1.1.14.
