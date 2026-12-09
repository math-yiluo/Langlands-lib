# The explicit associated sheaf of the integral Harris coefficient model

The full Harris coefficient level at a prime-to-\(p\) exponent is the product
of a tame coefficient level with the hyperspecial factor at \(p\).
`cmHarrisTameFullResidualEquiv` therefore identifies the tame residual
quotient with the residual quotient of the original full coefficient level.
On the integral trait model, the tame action on the normal cover is the
restriction of the full deck action along this equivalence.

The identity on the underlying cover induces the associated-sheaf comparison
via `etaleAssociatedCoverComparison`. With
`cmIntegralTraitNormalTorsor_genericComparison`, the inverse-image comparison
for an associated sheaf identifies the restriction of the explicit integral
sheaf with the original Harris coefficient sheaf. This is
`cmIntegralTraitTameCoefficientGenericIso`.

In the division case `D.IsDivision`, with the supplied integral properness
statement `IntegralDivisionProperStatement`, the explicit associated sheaf
and the corresponding stage of `cmIntegralTraitCoefficientModel` are both
finite locally constant. Composing their comparisons with the original
coefficient sheaf gives the generic-fibre isomorphism between them. By
`inverseImage_map_bijective_of_smoothTrait`, both maps of this isomorphism
lift uniquely to the smooth integral model. Injectivity on morphisms also
gives the two inverse identities. The resulting
`cmIntegralTraitTameCoefficientModelIso` commutes with the comparisons on
the generic fibre, as recorded by
`cmIntegralTraitTameCoefficientModelIso_generic`.
